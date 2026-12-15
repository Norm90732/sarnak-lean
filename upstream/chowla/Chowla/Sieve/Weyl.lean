module

public import Chowla.Sieve.Harmonic
public import OAI.Combinatorics.Progressions.Polynomial.SchmidtShortDualVector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # OAI's inverse Weyl inequality on a monomial -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

theorem monomial_identity (N j : ℕ) (x : ℝ) :
    polynomialExponentialSum (C x * X^j) N =
      harmonicSum (fun _ => 1) N j x := by
  unfold polynomialExponentialSum harmonicSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    rw [mem_range] at hn
    exact mem_Ico.mpr ⟨by omega, by omega⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_mul, eval_C, eval_pow, eval_X, Int.cast_natCast,
      Complex.ofReal_one, one_mul, ePhase]

theorem monomial_bound {j D P : ℕ} (hj : 0 < j) (hd : 0 < D) (hp : 0 < P)
    (hw : weylBudget (j-1) (32*D) ≤ P) :
    MonomialBound j P D (weylBudget (j-1) (32*D)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  intro x hx
  rw [← monomial_identity] at hx
  obtain ⟨q, hq, hq', a, ha⟩ := polynomial_weyl_inverse k (C x * X^(k+1))
    (show 2 ≤ 32*D by omega) (natDegree_C_mul_X_pow_le _ _) (show 0 < 2*P by positivity)
      (hw.trans (show P ≤ 2*P by omega)) hx
  refine ⟨q, hq, hq', a, ?_⟩
  rw [coeff_C_mul_X_pow, ite_eq_left rfl, le_div_iff₀ (by positivity)] at ha
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (show P ≤ 2*P by omega)) _) (abs_nonneg _)).trans ha

end Chowla.Sieve
