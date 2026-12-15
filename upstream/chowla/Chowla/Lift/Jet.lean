module

public import Chowla.Lift.Log
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.Monic

/-! # The polynomial logarithmic correction -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def jet (z : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | d+1 => jet z d + C ((-1:ℝ)^d / ((d+1:ℝ)*z^(d+1))) * (X - C z)^(d+1)

theorem jet_degree (z : ℝ) (d : ℕ) : (jet z d).natDegree ≤ d := by
  induction d with
  | zero => simp [jet]
  | succ d ih =>
    rw [jet]
    apply (natDegree_add_le _ _).trans
    exact max_le (ih.trans (Nat.le_succ d))
      ((natDegree_C_mul_le _ _).trans (by simp [natDegree_pow]))

theorem jet_top (z : ℝ) (d : ℕ) :
    (jet z (d+1)).coeff (d+1) = (-1:ℝ)^d / ((d+1:ℝ)*z^(d+1)) := by
  rw [jet,coeff_add,coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le (jet_degree z d)),
    zero_add,coeff_C_mul]
  have hm := ((monic_X_sub_C z).pow (d+1)).coeff_natDegree
  rw [natDegree_pow,natDegree_X_sub_C,mul_one] at hm
  rw [hm,mul_one]

theorem jet_eval (z t : ℝ) (d : ℕ) : (jet z d).eval t = partialLog d ((t-z)/z) := by
  induction d with
  | zero => simp [jet,partialLog]
  | succ d ih =>
    rw [jet,partialLog,eval_add,ih,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_C,div_pow,div_mul_eq_div_div]
    ring

theorem jet_error {z t : ℝ} (hz : 0 < z) (d : ℕ) (h : |(t-z)/z| ≤ 1/2) :
    |(jet z d).eval t - Real.log (t/z)| ≤ 2 * |(t-z)/z|^(d+1) := by
  rw [abs_sub_comm,jet_eval]
  have hcos : t/z = 1 + (t-z)/z := by field_simp; ring
  rw [hcos]
  exact remainder_bound d h

end Poly
end
end Chowla.Lift
