module

public import Chowla.Sieve.Distribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial accuracy in the depth parameter -/

@[expose] public section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

theorem eventual_accuracy (j d : ℕ) :
    ∀ᶠ R : ℕ in atTop, ∀ {P : ℕ}, threshold (j+1) R ≤ P →
      Accurate j P (R^d) (weight (j+1) R P) := by
  let C := 4^(2^(j+1)) * uniformityConstant (j+1)
  have hl : Tendsto (fun R : ℕ => C *
      ((R:ℝ)^(d * 2^(j+1)) * (2⁻¹:ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (d * 2^(j+1))
        (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds zero_lt_one)] with R hr herr
  intro P hp
  have hP : 0 < P := (Nat.zero_lt_one.trans (threshold_gt (j+1) hr)).trans_le hp
  have : NeZero (4*P) := ⟨(show 0 < 4*P by positivity).ne'⟩
  refine accurate_sieve fun a b => ?_
  apply le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^(j+1) ≠ 0) zero_le_one
  rw [one_pow, Nat.cast_pow, mul_pow, mul_pow, ← pow_mul]
  refine (mul_le_mul_of_nonneg_left
    (uniformity (Nat.succ_pos j) hr hp (show P ≤ 4*P by omega) a b) (by positivity)).trans ?_
  exact le_trans (le_of_eq (by unfold C; ring)) herr.le

/-- The price of extracting density 1/T is at most T¹² at depth T. -/
theorem eventual_mass_cost (s : ℕ) :
    ∀ᶠ T : ℕ in atTop, 8 * T * loss s T ≤ ((↑(T^12:ℕ)):ℝ) := by
  have hl : Tendsto (fun T : ℕ => (T:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0,
    hl.eventually (eventually_ge_atTop (8 * lossConstant s))] with T ht hc
  have ht' : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hc' : 8 * lossConstant s ≤ (T:ℝ)^2 :=
    hc.trans (by nlinarith only [ht'])
  rw [Nat.cast_pow]
  calc
    _ ≤ 8 * T * (lossConstant s * (T:ℝ)^9) :=
      mul_le_mul_of_nonneg_left (loss_le s ht) (by positivity)
    _ = (8 * lossConstant s) * (T:ℝ)^10 := by ring
    _ ≤ (T:ℝ)^2 * (T:ℝ)^10 := mul_le_mul_of_nonneg_right hc' (by positivity)
    _ = _ := by ring

end Chowla.Sieve
