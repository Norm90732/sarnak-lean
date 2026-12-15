module

public import Chowla.MarkedArithmetic.Range
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- The window detector only needs a low power of log log X as its log budget.
In particular p can be any sufficiently large fixed power of r. -/
structure Tests (R C : ℕ) (p B r : ℝ) : Prop where
  large : 100 ≤ r
  exponent : 2 ≤ C
  vertices : 1 ≤ R
  logBound : 4096*r^2 ≤ p
  maxLog : p+C ≤ exp (r/(16*C))
  maxPeriod : B ≤ exp (r/16)
  period : 0 ≤ B
  size : (R:ℝ) ≤ exp (r/16)

variable {R C : ℕ} {p B r : ℝ}

def highOrder (R C : ℕ) (p B : ℝ) := ⌈4*(R:ℝ)*((p+C)^C+B)⌉₊

lemma Tests.p_lower (h : Tests R C p B r) : 64 ≤ p := by
  nlinarith only [h.large,h.logBound]

lemma Tests.loss (h : Tests R C p B r) :
    (p+C)^C+B ≤ 2 * exp (r/16) := by
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by have := h.exponent; omega)
  have hp : 0 ≤ p+C := by linarith only [h.p_lower,hc]
  have he := pow_le_pow_left₀ hp h.maxLog C
  rw [← exp_nat_mul,show (C:ℝ)*(r/(16*C))=r/16 by field_simp] at he
  linarith only [he,h.maxPeriod]

lemma Tests.power (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ 10*exp (r/8) := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have := h.period
  have he := mul_le_mul h.size h.loss (by positivity) (exp_pos _).le
  rw [show r/8 = r/16+r/16 by ring,exp_add]
  linarith only [he]

lemma ten_mul (hr : 100 ≤ r) : 10*exp (r/8) * r ≤ exp r := by
  have h0 : 0 ≤ r := by linarith
  have he := add_one_le_exp (7*r/16)
  have h1 := mul_self_le_mul_self (by positivity) he
  rw [← exp_add,show 7*r/16+7*r/16=7*r/8 by ring] at h1
  have h2 : 10*r ≤ exp (7*r/8) := by nlinarith only [hr,h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (r/8)).le
  rw [← exp_add,show 7*r/8+r/8 = r by ring] at h3
  linarith only [h3]

lemma Tests.power_bound (h : Tests R C p B r) :
    5*(R:ℝ)*((p+C)^C+B) ≤ exp r/r := by
  rw [le_div_iff₀ (by linarith only [h.large])]
  exact (mul_le_mul_of_nonneg_right h.power (show 0 ≤ r by linarith only [h.large])).trans
    (ten_mul h.large)

lemma Tests.slots (h : Tests R C p B r) :
    (↑(R+highOrder R C p B:ℕ):ℝ) ≤ exp r := by
  have hp : 0 ≤ p := by linarith only [h.p_lower]
  have h0 := h.period
  have hpos : 0 ≤ 4*(R:ℝ)*((p+C)^C+B) := by positivity
  have he := Nat.ceil_lt_add_one hpos
  have h1 : (R:ℝ) ≤ exp (r/8) := h.size.trans
    (exp_le_exp.mpr (by linarith only [h.large]))
  have h2 := ten_mul h.large
  have h3 := mul_le_mul_of_nonneg_right h.large (exp_pos (r/8)).le
  unfold highOrder
  rw [Nat.cast_add]
  linarith only [h1,h2,h3,he,h.power,add_one_le_exp (r/8),h.large]

lemma Tests.high (h : Tests R C p B r) :
    4*(R:ℝ)*((p+C)^C+B) ≤ p * (highOrder R C p B:ℝ) := by
  apply (Nat.le_ceil _).trans
  exact le_mul_of_one_le_left (by positivity) (by linarith only [h.p_lower])

variable {i n : ℕ} {P U H N L : ℝ}

lemma Range.test_envelope (w : Range i n P U H N L r) (h : Tests R C p B r) :
    Envelope (R+highOrder R C p B) i n P U H N L p := by
  apply w.envelope h.slots h.p_lower
  have hr : 0 ≤ r := by linarith only [w.large]
  linarith only [h.logBound,mul_le_mul_of_nonneg_left w.slots hr,sq_nonneg r]

end Chowla.MarkedArithmetic
