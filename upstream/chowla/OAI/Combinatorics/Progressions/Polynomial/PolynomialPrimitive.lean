/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Tactic

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

open Polynomial

variable {A : Type*} [CommRing A] [Algebra ℚ A]

noncomputable def polynomialPrimitive (p : Polynomial A) : Polynomial A :=
  p.sum fun n a => monomial (n + 1) (((n + 1 : ℕ) : ℚ)⁻¹ • a)

@[simp] theorem polynomialPrimitive_derivative (p : Polynomial A) :
    (polynomialPrimitive p).derivative = p := by
  classical
  have hcoef (n : ℕ) (a : A) :
      (((n + 1 : ℕ) : ℚ)⁻¹ • a) * ((n : A) + 1) = a := by
    rw [← Nat.cast_add_one, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]
  simp only [polynomialPrimitive, sum_def, derivative_sum, derivative_monomial_succ, hcoef]
  exact sum_monomial_eq p

@[simp] theorem polynomialPrimitive_eval_zero (p : Polynomial A) :
    (polynomialPrimitive p).eval 0 = 0 := by
  classical
  simp only [polynomialPrimitive, sum_def, eval_finsetSum, eval_monomial]
  simp

omit [Algebra ℚ A] in
theorem polynomial_eq_of_derivative_of_eval_zero [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : p.derivative = q.derivative)
    (hzero : p.eval 0 = q.eval 0) : p = q := by
  have hd : (p - q).derivative = 0 := by rw [derivative_sub, hderiv, sub_self]
  apply sub_eq_zero.mp
  apply Polynomial.ext
  intro n
  rw [coeff_zero]
  cases n with
  | zero => simpa only [← coeff_zero_eq_eval_zero, coeff_sub, sub_eq_zero] using hzero
  | succ k =>
    have h := congrArg (fun r : Polynomial A => r.coeff k) hd
    rw [coeff_derivative, coeff_zero, ← Nat.cast_add_one, ← nsmul_eq_mul'] at h
    exact (nsmul_eq_zero_iff_right (Nat.succ_ne_zero k)).mp h

theorem polynomialPrimitive_unique [IsAddTorsionFree A]
    {p q : Polynomial A} (hderiv : q.derivative = p) (hzero : q.eval 0 = 0) :
    polynomialPrimitive p = q := by
  apply polynomial_eq_of_derivative_of_eval_zero
  · simpa using hderiv.symm
  · simpa using hzero.symm

end Erdos3

end

end OAI
