module

public import Chowla.Prefix.Scheduled
public import Chowla.Sample.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform numerical bounds for the prime-row comparison -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Scheduled

variable {Q P : ℕ} {B₀ ε : ℝ}

private def majorant (Q : ℕ) : ℝ := exp (5 * exp (u Q / 4))

private theorem majorant_sq (a : Large Q) : majorant Q ^ 2 ≤ (Q:ℝ) := by
  have hw : 10 ≤ exp (3 * u Q / 4) := by
    linarith only [a.hu, add_one_le_exp (3*u Q/4)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (u Q/4)).le
  rw [← exp_add, show 3 * u Q / 4 + u Q / 4 = u Q by ring, a.exp_u] at he
  have hq : (0:ℝ) < Q := zero_lt_one.trans a.q1
  rw [← log_le_log_iff (by unfold majorant; positivity) hq, Real.log_pow,
    majorant, log_exp, Nat.cast_ofNat]
  linarith only [he]

private theorem u_le_majorant (a : Large Q) : u Q ≤ majorant Q := by
  unfold majorant
  linarith only [a.hu, add_one_le_exp (u Q / 4), add_one_le_exp (5 * exp (u Q / 4))]

private theorem majorant_le (a : Large Q) : majorant Q ≤ (Q:ℝ) :=
  (le_self_pow₀ (a.u1.trans (u_le_majorant a)) (show (2:ℕ) ≠ 0 by decide)).trans
    (majorant_sq a)

theorem log_prime_scale (a : Large Q) (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    log P ≤ exp (exp (u Q / 4)) := by
  have hn : (n Q:ℝ)^7 ≤ u Q ^ 14 := by
    rw [show (14:ℕ) = 2*7 by decide, pow_mul]
    exact pow_le_pow_left₀ (by positivity) a.nhi 7
  refine (Real.log_le_log (Nat.cast_pos.mpr hp) hX).trans ?_
  rw [log_X]
  apply exp_le_exp.mpr
  linarith only [a.late_E (show n Q ≤ n Q from le_rfl), hn,
    a.tiny_pow (show 14 ≤ 20 by decide), (by positivity : 0 ≤ (n Q:ℝ)^7)]

private theorem product_bound (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hp : 0 < P) (hX : (P:ℝ) ≤ X Q (n Q)) :
    (B Q B₀ (h Q))^2 * log P ≤ majorant Q := by
  have hB : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
    rw [← log_le_log_iff (B_pos Q (zero_lt_one.trans_le hb) _) (exp_pos _), log_exp]
    exact a.log_B hb hb' a.hm
  refine (mul_le_mul_of_nonneg_left (log_prime_scale a hp hX) (sq_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (B_pos _ (zero_lt_one.trans_le hb) _).le hB 2) (exp_pos _).le).trans_eq ?_
  rw [sq, ← exp_add, ← exp_add, majorant]
  exact congrArg exp (by ring)

/-- On the actual schedule the explicit prime-row cost conditions reduce
to upper and lower bounds for the single prime scale and the seed cap. -/
theorem costs (a : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hP : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hε : 20000000 ≤ ε^2 * u Q) :
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  have hp : 0 < P := (Nat.zero_le _).trans_lt (top a.ranges hP)
  have hq : (2:ℝ) ≤ Q := by exact_mod_cast a.q2
  have hB := a.B_one hb (h Q)
  have hqK : (Q:ℝ)^2 ≤ cutoff Q := by exact_mod_cast cutoff_lower a.ranges
  refine ⟨cutoff_large a.ranges, hP, ?_, hq, hqK, hB, ?_, ?_⟩
  · have h₁ : exp (exp (u Q / 4)) ≤ majorant Q :=
      exp_le_exp.mpr (le_mul_of_one_le_left (exp_pos _).le (by norm_num))
    exact (log_prime_scale a hp hX).trans ((h₁.trans (majorant_le a)).trans
      ((le_self_pow₀ a.q1.le (by decide : (2:ℕ) ≠ 0)).trans hqK))
  · have ht : 4 ≤ exp (3 * exp (u Q / 4)) := by
      linarith only [a.hu, add_one_le_exp (u Q/4), add_one_le_exp (3 * exp (u Q/4))]
    have he : B Q B₀ (h Q) ≤ exp (2 * exp (u Q / 4)) := by
      rw [← log_le_log_iff (zero_lt_one.trans_le hB) (exp_pos _), log_exp]
      exact a.log_B hb hb' a.hm
    refine (mul_le_mul ht he (zero_le_one.trans hB) (exp_pos _).le).trans
      (le_trans ?_ (majorant_le a))
    rw [← exp_add, majorant, show (3:ℝ)*exp (u Q/4) + 2*exp (u Q/4) = 5*exp (u Q/4) by ring]
  · have h := hε.trans (mul_le_mul_of_nonneg_left (u_le_majorant a) (sq_nonneg _))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (product_bound a hb hb' hp hX) (by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right h (zero_le_one.trans (a.u1.trans (u_le_majorant a)))).trans ?_
    rw [mul_assoc, ← sq]
    exact mul_le_mul_of_nonneg_left (majorant_sq a) (sq_nonneg _)

theorem costs_eventually (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
      cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
      Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε := by
  filter_upwards [large, u_atTop.eventually_ge_atTop (20000000 / ε^2)]
    with Q a hu B₀ P hb hb' hP hX
  exact costs a hb hb' hP hX ((div_le_iff₀ (pow_pos hε 2)).mp hu |>.trans_eq (mul_comm _ _))

end Scheduled

end Chowla.Prefix
