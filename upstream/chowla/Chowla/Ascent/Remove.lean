module

public import Chowla.Ascent.FixedStep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Removing the extra mark after averaging the fresh bins -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {H t m M : ℕ} (u : Cut) (w : Weight) (a : Code H)

theorem err_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) {f : Obs} (hf : UnitBound f) :
    err u t f (fun z => w.W z * G z) a ≤ err u t f w.W a + 4 * √R := by
  let g (z : ℕ) := w.W z * |G z - 1|
  have h₁ : Haar.Depends m (fun z => G z - 1) := hG.map (· - 1)
  have hg : Haar.Depends M g := (w.periodic.of_dvd hw).mul ((h₁.of_dvd hm).map abs)
  have hL := Haar.mean_mul_abs_le M hw hm hc.symm w.periodic h₁ (w.mean_le u hw) hr
  have hsum : Bdd (fun _ n => ∑ i : Fin H, g (n+i)) :=
    bdd_sum univ (fun i : Fin H => fun _ n => g (n+i)) fun i _ => (hg.shift i).bdd
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  have hpt : I u t (blockLoss f (fun z => w.W z * G z) a) ≤
      I u t (blockLoss f w.W a) +
      4 * ((H:ℝ) * (t * Haar.mean M g)) := by
    rw [← Haar.I_eq_mean u t M hg, ← I_shiftSum u t H hg.bdd,
      ← I_const_mul u t _ hsum,
      ← I_add u t (blockLoss_bdd a hf.bdd w.bdd) ((bdd_const _).mul hsum)]
    refine I_mono u t (blockLoss_bdd (W := fun n => w.W n * G n) a hf.bdd hwg)
      ((blockLoss_bdd a hf.bdd w.bdd).add ((bdd_const 4).mul hsum)) ?_
    intro X n
    rw [blockLoss, blockLoss, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hx := mul_nonneg (w.nonneg (n+i)) (abs_nonneg (G (n+i)-1))
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self (G (n+i)-1))
      (w.nonneg (n+i))) (letter_sq_le a hf X n i) (sq_nonneg _) hx
    unfold g
    linarith only [h]
  unfold err
  refine le_trans (div_le_div_of_nonneg_right hpt (by positivity)) ?_
  rw [add_div]
  refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 4)))
  exact le_of_eq (by unfold g; field_simp)

theorem risk_remove [NeZero M] {G : ℕ → ℝ} (hw : w.M ∣ M) (hm : m ∣ M)
    (hc : m.Coprime w.M) (hG : Haar.Depends m G)
    {R : ℝ} (hr : Haar.mean M (fun z => (G z - 1)^2) ≤ R)
    (ht : 0 < t) (hH : 0 < H) :
    risk u t (fun z => w.W z * G z) a ≤ risk u t w.W a + 4 * √R := by
  have hwg : Bdd (fun _ n => w.W n * G n) := w.bdd.mul (hG.of_dvd hm).bdd
  refine le_of_tendsto_of_tendsto
    (tendsto_err (W := fun n => w.W n * G n) u t hwg a)
    ((tendsto_err u t w.bdd a).add_const _) ?_
  exact (eventually_unit u).mono (fun _ hf => err_remove u w a hw hm hc hG hr ht hH hf)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
open StageBins

/-- The lower code is fixed before the fresh bins are sampled. -/
theorem risk_over_bins (hs : Separate s) (hc : (q s).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) {α : ℝ} (hα : budget s ≤ α) :
    (∑ x, prior s x * risk u t
      (fun z => w.W z * Fixed.A (chosen s x) z) a) ≤
        risk u t w.W a + 4 * √(Real.exp α - 1) := by
  let M := w.M * q s
  let : NeZero M := ⟨(Nat.mul_pos w.pos (q_pos s)).ne'⟩
  have hw : w.M ∣ M := dvd_mul_right _ _
  have hm : q s ∣ M := dvd_mul_left _ _
  let G := fun z => ∑ x, prior s x * Fixed.A (chosen s x) z
  let F := fun x z => w.W z * Fixed.A (chosen s x) z
  have he : Haar.mixture (prior s) F = fun z => w.W z * G z := by
    funext z
    simp only [Haar.mixture, G, F, mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hF (x) : Bdd (fun _ z => F x z) := by
    let b := chosen s x
    have hu := bdd_expect univ
      (fun c : Fixed.Choice b => fun _ n => w.W n * Fixed.U b c n)
      (fun c _ => w.row_bdd b c)
    simpa only [F, b, Fixed.A, mul_expect] using hu
  rw [risk_mixture u t (prior s) F a hF, he]
  exact risk_remove u w a hw hm hc (hs.A_density hm).depends
    ((hs.variance_A hm).trans (sub_le_sub (Real.exp_le_exp.mpr hα) le_rfl)) ht hH

end Chowla.Ascent
