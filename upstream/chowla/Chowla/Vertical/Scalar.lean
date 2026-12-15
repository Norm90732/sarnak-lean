module

public import Chowla.Transport.Orbit
public import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-! # Scalar projection of a one-variable vector polynomial -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators
namespace Chowla.Vertical
open Transport

theorem scalar_orbit {V : Type*} [AddCommGroup V] [Module ℚ V]
    (L : V →ₗ[ℚ] ℝ) (P : VectorPolynomial Unit ℚ V) {s : ℕ}
    (hd : DegreeLE (fun _ => 1) s P) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ s ∧ ∀ n : ℤ,
      L (eval (fun _ => (n:ℚ)) P) = Q.eval (n:ℝ) := by
  classical
  let f (a : Unit →₀ ℕ) := Polynomial.monomial (deg a) (L (coefficients P a))
  refine ⟨∑ a ∈ (coefficients P).support, f a,
    Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a ha =>
      (Polynomial.natDegree_monomial_le _).trans ((degreeLE_iff _ _ _).mp hd a ha)),?_⟩
  intro n
  have ha (a : Unit →₀ ℕ) : (a.prod fun _ i => (n:ℚ)^i) = (n:ℚ)^deg a := by
    conv_lhs => rw [← monoIndex_deg a]
    simp only [monoIndex,Finsupp.prod_single_index,pow_zero]
  conv_lhs => rw [← sum_monomial_coefficients P]
  simp only [Finsupp.sum,map_sum,eval_monomial,ha,map_smul,Polynomial.eval_finsetSum,
    f,Polynomial.eval_monomial]
  exact sum_congr rfl fun a _ => by simp [Rat.smul_def,mul_comm]

end Chowla.Vertical

