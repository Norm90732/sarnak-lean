module

public import Chowla.Ascent.FitLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Refinement of predictions after a fixed dilation -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law
open scoped Topology
namespace Chowla.Ascent

variable {H t d : ℕ} {W : ℕ → ℝ} {f g : Obs} (u : Cut)

private theorem abs_sq_diff {x y z : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |(x-z)^2 - (y-z)^2| ≤ 4*|x-y| := by
  rw [sq_sub_sq, sub_sub_sub_cancel_right, abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  linarith [(abs_sub _ _).trans (add_le_add hx hz),
    (abs_sub _ _).trans (add_le_add hy hz)]

theorem I_shiftSum (t H : ℕ) (hf : Bdd f) :
    I u t (fun X n => ∑ i : Fin H, f X (n+i)) = (H:ℝ) * I u t f := by
  rw [I_sum u t univ (fun i : Fin H => fun X n => f X (n+i))
    (fun i _ => hf.comp (· + i.val))]
  simp only [I_shift u t hf, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem abs_err_sub (t : ℕ) (a : Code H) {C : ℝ} (hW : ∀ z, |W z| ≤ C)
    (hf : UnitBound f) (hg : UnitBound g) :
    |err u t f W a - err u t g W a| ≤
      (4*C*H / (t*(H:ℝ))) * I u t (fun X n => |f X n - g X n|) := by
  have hw : Bdd (fun _ n => W n) := ⟨C, fun _ n => hW n⟩
  have hC := (abs_nonneg _).trans (hW 0)
  have hfb := blockLoss_bdd a hf.bdd hw
  have hgb := blockLoss_bdd a hg.bdd hw
  let e : Obs := fun X n => |f X n - g X n|
  have he : Bdd e := (hf.bdd.sub hg.bdd).abs
  have hsum : Bdd (fun X n => ∑ i : Fin H, e X (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun X n => e X (n+i))
      (fun i _ => he.comp (· + i.val))
  unfold err
  rw [← sub_div, abs_div, abs_of_nonneg (show 0 ≤ t*(H:ℝ) by positivity),
    div_mul_eq_mul_div, ← I_sub u t hfb hgb, mul_assoc (4*C), ← I_shiftSum u t H he,
    ← I_const_mul u t _ hsum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_I_le u t (hfb.sub hgb)).trans ?_
  apply I_mono u t (hfb.sub hgb).abs ((bdd_const _).mul hsum)
  intro X n
  rw [blockLoss, blockLoss, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, abs_mul]
  refine le_trans (mul_le_mul (hW _) (abs_sq_diff (hf _ _) (hg _ _)
    (a.abs_le X n i)) (abs_nonneg _) hC) ?_
  unfold e
  exact le_of_eq (by ring)

def pull (d : ℕ) (f : Obs) : Obs := fun X n => L d * f X (d*n)

theorem pull_unit (d : ℕ) (hf : UnitBound f) : UnitBound (pull d f) := by
  intro X n
  rw [pull, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hf _ _)).trans (abs_L d)

theorem tendsto_pull_dist (t : ℕ) (hd : 0 < d) :
    Tendsto (fun f => I u t (fun X n => |pull d f X n - f X n|))
      (fits u : Filter Obs) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := (ε/2)^2 / (4*((t:ℝ)+1))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 4*t*δ ≤ (ε/2)^2 := by
    rw [mul_comm _ δ, show δ = (ε/2)^2 / (4*((t:ℝ)+1)) from rfl, div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (sq_nonneg _)
      (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
  filter_upwards [eventually_fit u (d*t) hδ, eventually_fit u t hδ] with f hf hg
  have h := hf.dilate hd
  have hn := I_nonneg u t (h.bound.bdd.sub hg.bound.bdd).abs (fun _ _ => abs_nonneg _)
  unfold pull
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  exact (h.dist_le hg (half_pos hε).le he).trans_lt (half_lt_self hε)

/-- The same limiting error is obtained after pulling the target down
by any fixed positive divisor. No uniformity in the divisor is required. -/
theorem tendsto_err_pull (t : ℕ) (hd : 0 < d) (hW : Bdd (fun _ n => W n))
    (a : Code H) : Tendsto (fun f => err u t (pull d f) W a)
      (fits u : Filter Obs) (𝓝 (risk u t W a)) := by
  have h := tendsto_err u t hW a
  obtain ⟨C, hC⟩ := hW
  have he : Tendsto (fun f => err u t (pull d f) W a - err u t f W a)
      (fits u : Filter Obs) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb := (tendsto_pull_dist u t hd).const_mul (4*C*H / (t*(H:ℝ)))
    rw [mul_zero] at hb
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_unit u] with f hf
    rw [Real.norm_eq_abs]
    exact abs_err_sub u t a (fun n => hC 0 n) (pull_unit d hf) hf
  simpa only [sub_add_cancel, zero_add] using he.add h

end Chowla.Ascent
