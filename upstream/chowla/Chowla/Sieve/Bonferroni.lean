module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Even Bonferroni truncations for a block of primes

The only counting variable here is the number of divisors in one block.
The exponential remainder bound applies jointly to a finite family of
integers, without any assumption about independence between them.
-/

@[expose] public section
noncomputable section

open Finset
namespace Chowla.Sieve

/-- Inclusion-exclusion through degree `2 * r`. -/
def trunc (r n : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), (-1 : ℝ) ^ a * (n.choose a : ℝ)

@[simp] theorem trunc_zero (r : ℕ) : trunc r 0 = 1 := by
  unfold trunc
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro i _ hi
    rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi)]
    simp

theorem trunc_succ (r n : ℕ) : trunc r (n + 1) = (n.choose (2 * r) : ℝ) := by
  have h := congrArg (fun z : ℤ => (z : ℝ))
    (Int.alternating_sum_range_choose_eq_choose (n := n) (m := 2 * r))
  push_cast at h
  simpa [trunc, pow_mul] using h

theorem trunc_nonneg (r n : ℕ) : 0 ≤ trunc r n := by
  cases n with
  | zero => simp
  | succ n => rw [trunc_succ]; positivity

theorem trunc_le (r n : ℕ) : trunc r n ≤ (2 : ℝ) ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ]
    exact_mod_cast (Nat.choose_le_two_pow n (2 * r)).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))

theorem trunc_eq_indicator {r n : ℕ} (h : n ≤ 2 * r) :
    trunc r n = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [trunc_succ, Nat.choose_eq_zero_of_lt (show n < 2 * r by omega)]
    simp

variable {ι : Type*}

theorem trunc_prod_le (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    (∏ i ∈ S, trunc r (n i)) ≤ (2 : ℝ) ^ (∑ i ∈ S, n i) := by
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun i _ => trunc_nonneg _ _) (fun i _ => trunc_le _ _)

theorem trunc_prod_indicator (S : Finset ι) (n : ι → ℕ) (r : ℕ)
    (h : ∑ i ∈ S, n i ≤ 2 * r) :
    (∏ i ∈ S, trunc r (n i)) = if ∑ i ∈ S, n i = 0 then 1 else 0 := by
  split
  next h0 =>
    exact prod_eq_one fun i hi =>
      by rw [show n i = 0 from Nat.eq_zero_of_le_zero
        ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h0.le), trunc_zero]
  next h0 =>
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
    refine prod_eq_zero hi ?_
    rw [trunc_eq_indicator ((single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans h)]
    simp [hne]

/-- The numerator error is zero below the truncation threshold. Above
it a factor of two per hit absorbs the entire product. -/
theorem trunc_prod_error (S : Finset ι) (n : ι → ℕ) (r : ℕ) :
    |(∏ i ∈ S, trunc r (n i)) - (if ∑ i ∈ S, n i = 0 then 1 else 0)|
      ≤ (4 : ℝ) ^ (∑ i ∈ S, n i) / 2 ^ (2 * r) := by
  by_cases h : ∑ i ∈ S, n i ≤ 2 * r
  · rw [trunc_prod_indicator S n r h, sub_self, abs_zero]
    positivity
  have hn : ∑ i ∈ S, n i ≠ 0 := by omega
  rw [ite_eq_right hn, sub_zero, abs_of_nonneg (prod_nonneg fun i _ => trunc_nonneg _ _)]
  refine (trunc_prod_le S n r).trans ?_
  rw [le_div_iff₀ (by positivity), ← pow_add, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

end Chowla.Sieve
