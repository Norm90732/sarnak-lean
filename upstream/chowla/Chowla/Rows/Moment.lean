module

public import Chowla.Rows.Sites
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compensated single-site exponential moments -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- Parameters for simultaneous row comparisons, before choosing the dictionary. -/
structure Rate (B R δ D t : ℝ) : Prop where
  small : 0 < δ
  unit : δ ≤ 1
  cutoff : 1 ≤ D
  tail : R ≤ D * δ
  pos : 0 < t
  slope : 160 * t * B * D ≤ δ

/-- The untruncated one-site estimates. A missing prime in the top row
may decrease the mean by at most δ. -/
structure Marginal (M : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ Z n
  lower : 1 - δ ≤ Haar.mean M Z
  upper : Haar.mean M Z ≤ 1
  second : Haar.mean M (fun n => Z n ^ 2) ≤ R

def clip (D : ℝ) (Z : ℕ → ℝ) (n : ℕ) := min (Z n) D

def payoff (δ t w f z : ℝ) := t*w*(f*(z-1) - 16*δ)

variable {M : ℕ} [NeZero M] {Z : ℕ → ℝ} {B R δ D t w f : ℝ}

theorem Marginal.clip_tail (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Z n - clip D Z n) ≤ δ := by
  have hD : 0 < D := by linarith [hr.cutoff]
  rw [← mul_le_mul_iff_right₀ hD, ← mean_const_mul]
  refine (mean_mono M (g := fun n => Z n ^ 2) ?_).trans (hZ.second.trans hr.tail)
  intro n
  unfold clip
  rcases le_total (Z n) D with h | h
  · rw [min_eq_left h, sub_self, mul_zero]
    exact sq_nonneg _
  rw [min_eq_right h]
  nlinarith [sq_nonneg (Z n - D)]

theorem Marginal.clip_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t) :
    |Haar.mean M (clip D Z) - 1| ≤ 2 * δ := by
  have ha := hZ.clip_tail hr
  rw [mean_sub] at ha
  have hb : Haar.mean M (clip D Z) ≤ Haar.mean M Z :=
    mean_mono M fun _ => min_le_left _ _
  rw [abs_le]
  constructor <;> linarith [hZ.lower, hZ.upper, hr.small]

private theorem payoff_abs (hδ : 0 < δ) (ht : 0 < t) (hw : 0 ≤ w)
    (hf : |f| ≤ 4) (z : ℝ) :
    |payoff δ t w f z| ≤ t*w*(4*|z-1| + 16*δ) := by
  unfold payoff
  rw [abs_mul, abs_of_nonneg (show 0 ≤ t*w by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ 16*δ by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right hf (abs_nonneg _)) le_rfl

omit [NeZero M] in
theorem payoff_small (hr : Rate B R δ D t) (hw : 0 ≤ w) (hb : w ≤ B)
    (hf : |f| ≤ 4) {z : ℝ} (hz : 0 ≤ z) (hd : z ≤ D) :
    |payoff δ t w f z| ≤ δ / 8 := by
  have ht := hr.pos
  have hD := hr.cutoff
  have hx : |z-1| ≤ D := by rw [abs_le]; constructor <;> linarith
  apply le_trans (payoff_abs hr.small ht hw hf z)
  calc
    _ ≤ t*B*(20*D) := mul_le_mul (mul_le_mul_of_nonneg_left hb ht.le)
      (by linarith [hr.unit]) (by have := hr.small; positivity) (by have := hw.trans hb; positivity)
    _ ≤ _ := by linarith only [hr.slope]

private theorem exp_bounds {x : ℝ} (hx : |x| ≤ 1/8) :
    1/2 ≤ exp x ∧ exp x ≤ 2 := by
  have hm := (abs_le.mp (abs_exp_sub_one_sub_id_le (hx.trans (by norm_num)))).2
  have hv := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hv
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hx).2, add_one_le_exp x]

theorem Marginal.exp_bounds (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) (n : ℕ) :
    1/2 ≤ exp (payoff δ t w f (clip D Z n)) ∧ exp (payoff δ t w f (clip D Z n)) ≤ 2 :=
  Rows.exp_bounds <| (payoff_small hr hw hb hf
    (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)).trans
      (by linarith [hr.unit])

/-- The compensation is proportional to the actual old weight at a site,
so taking out a deterministic upper bound for the entire row is unnecessary. -/
theorem Marginal.exp_mean (hZ : Marginal M Z R δ) (hr : Rate B R δ D t)
    (hw : 0 ≤ w) (hb : w ≤ B) (hf : |f| ≤ 4) :
    Haar.mean M (fun n => exp (payoff δ t w f (clip D Z n))) ≤ 1 := by
  let F (n) := payoff δ t w f (clip D Z n)
  have hδ := hr.small
  have ht := hr.pos
  have hu (n) : exp (F n) ≤ F n + 1 + (δ/8) * |F n| := by
    have hs : |F n| ≤ δ/8 := payoff_small hr hw hb hf
      (le_min (hZ.nonneg n) (zero_le_one.trans hr.cutoff)) (min_le_right _ _)
    have hx := (abs_le.mp (abs_exp_sub_one_sub_id_le (hs.trans (by linarith [hr.unit])))).2
    have hg := mul_le_mul_of_nonneg_right hs (abs_nonneg (F n))
    rw [← sq, sq_abs] at hg
    linarith only [hx, hg]
  have hmean : Haar.mean M F ≤ t*w*(-8*δ) := by
    unfold F payoff
    rw [mean_const_mul, mean_sub, mean_const_mul, mean_sub, mean_const, mean_const]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have he := mul_le_mul hf (hZ.clip_mean hr) (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    linarith only [(le_abs_self _).trans he]
  have hma : Haar.mean M (fun n => |F n|) ≤ t*w*24 := by
    have hg : Haar.mean M (fun n => |clip D Z n - 1|) ≤ 2 := by
      have he (n) : |clip D Z n - 1| ≤ Z n + 1 := by
        have hlo : 0 ≤ clip D Z n := le_min (hZ.nonneg _) (zero_le_one.trans hr.cutoff)
        have hhi : clip D Z n ≤ Z n := min_le_left _ _
        rw [abs_le]; constructor <;> linarith [hZ.nonneg n]
      refine (mean_mono M he).trans ?_
      rw [mean_add, mean_const]
      linarith [hZ.upper]
    refine (mean_mono M (fun n => payoff_abs hδ ht hw hf (clip D Z n))).trans ?_
    rw [mean_const_mul, mean_add, mean_const_mul, mean_const]
    exact mul_le_mul_of_nonneg_left (by linarith [hr.unit]) (by positivity)
  refine (mean_mono M hu).trans ?_
  rw [mean_add, mean_add, mean_const, mean_const_mul]
  linarith only [hmean, mul_le_mul_of_nonneg_left hma hδ.le,
    show 0 ≤ δ * t * w by positivity]

end Chowla.Rows
