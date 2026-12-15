/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import OAI.Combinatorics.Progressions.Estimates.PrincipalBlockExponent

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem monomialScale_productBlockExponent {K : Type*} {h : ℕ}
    (principal : Fin h → K) (T : K → ℝ) :
    monomialScale T (productBlockExponent principal) = ∏ v, T (principal v) := by
  have he := congrArg (MvPolynomial.eval T) (productBlockExponent_monomial principal (1 : ℝ))
  simpa only [MvPolynomial.eval_monomial, one_mul, map_mul, map_prod, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Finsupp.prod, monomialScale] using he

theorem monomialScale_canonicalPrincipal {D G : Type*} {B : D → Type*}
    (h : D → ℕ) (T : SamplerTupleIndex G B h → ℝ) (d : D) (b : B d) :
    monomialScale T (canonicalPrincipalExponent h d b) = ∏ v, T (.inr ⟨d, b, v⟩) :=
  monomialScale_productBlockExponent _ T

end Erdos3

end

end OAI
