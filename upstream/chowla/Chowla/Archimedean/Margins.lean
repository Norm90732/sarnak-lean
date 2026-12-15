module

public import Chowla.Terminal.Rate

/-! # The logarithmic factors in the terminal Mellin estimate -/

@[expose] public section
noncomputable section
open Real Filter

namespace Chowla.Terminal
open Ladder

/-- Every fixed power of log x is eventually below x, in logarithms. -/
theorem log_room (C : ℝ) : ∀ᶠ x : ℝ in atTop, C * R x ≤ log x := by
  have h := (Real.tendsto_exp_div_pow_atTop 1).comp R_tendsto
  filter_upwards [h.eventually_ge_atTop C,R_tendsto.eventually_gt_atTop 0,
    eventually_gt_atTop (1:ℝ)] with x hu hr hx
  change C ≤ exp (R x) / R x ^ 1 at hu
  rwa [pow_one, le_div_iff₀ hr,show exp (R x) = log x from exp_log (log_pos hx)] at hu

/-- The polynomial moment loss in the Mellin estimate. -/
theorem moment_room (j : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ exp ((1/400)*R x) := by
  let c : ℝ := 3 * (2+2*((j:ℝ)+1))^(j+1)
  let d : ℕ := 5*(j+1)
  filter_upwards [R_tendsto.eventually_ge_atTop c,R_tendsto.eventually_gt_atTop 0,
    tendsto_log_R.eventually_ge_atTop ((d+1:ℕ):ℝ),rate_lt_exp 2
      (by norm_num : (0:ℝ)<1/400)] with x h₁ hr h₂ h₃
  have h₄ : 0 ≤ log (R x) := (Nat.cast_nonneg _).trans h₂
  calc
    _ = c * R x ^ d := by unfold c d; rw [pow_mul,mul_pow]; ring
    _ ≤ R x ^ (d+1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ ≤ rate x 2 := by
      rw [← rate_one hr]
      exact rate_nat_pow h₂ h₄ 1
    _ ≤ _ := h₃.le

/-- Two factors of K in the periodic reduction and another K for the
desired final saving. -/
theorem period_room (k : ℕ) :
    ∀ᶠ x : ℝ in atTop,
    10^20 * rate x k ^ 3 ≤ exp ((1/400)*R x) := by
  filter_upwards [R_tendsto.eventually_ge_atTop (10^20),tendsto_log_R.eventually_ge_atTop 3,
    rate_lt_exp (max 1 (k+1) + 1) (by norm_num : (0:ℝ)<1/400)] with x h₁ h₂ h₃
  have hr : 0 < R x := lt_of_lt_of_le (by norm_num) h₁
  calc
    _ ≤ rate x 1 * rate x (k+1) := mul_le_mul
      (h₁.trans_eq (rate_one hr).symm)
      (rate_nat_pow (by simpa using h₂) (by linarith) k) (pow_nonneg (rate_pos _ _).le _) (rate_pos ..).le
    _ ≤ _ := (rate_max_mul (by linarith) _ _).trans h₃.le

structure ArchSpace (x : ℝ) (j k : ℕ) (a B C : ℝ) : Prop where
  start : 2 ≤ x
  scale : 1 ≤ R x
  power : 20*(j:ℝ)*R x ≤ log x
  upper : 10*B*R x ≤ log x
  length : C*R x ≤ log x
  period : rate x k < exp (a*R x)
  coeff : 3*((R x)^5*(2+2*((j:ℝ)+1)))^(j+1) ≤ exp ((1/400)*R x)
  saving : 10^20 * rate x k ^ 3 ≤ exp ((1/400)*R x)

theorem arch_space {a : ℝ} (ha : 0 < a) (B C : ℝ) (j k : ℕ) :
    ∀ᶠ x : ℝ in atTop, ArchSpace x j k a B C := by
  filter_upwards [eventually_ge_atTop (2:ℝ),R_tendsto.eventually_ge_atTop 1,
    log_room (20*j),log_room (10*B),log_room C,rate_lt_exp k ha,
    moment_room j,period_room k] with x h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  exact ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩

end Chowla.Terminal
