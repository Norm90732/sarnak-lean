/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import OAI.Combinatorics.Progressions.Polynomial.PolynomialParameterContinuity

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

theorem polynomialColumns_norm_le_on_box {P I J : Type*} [Fintype P] [Fintype I] [Fintype J]
    (p : I → J → MvPolynomial P ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ i j, realPolynomialMass (p i j) ≤ C) (x : P → ℝ) (hx : ‖x‖ ≤ 1) :
    ‖polynomialColumns p x‖ ≤ Fintype.card J * C := by
  apply matrixSupCLM_norm_le _ hC
  intro i j
  exact (mvPolynomial_eval_abs_le_sum_coeff (p i j) x
    (fun k => (norm_le_pi_norm x k).trans hx)).trans (hc i j)

end Erdos3

end

end OAI
