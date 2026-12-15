module

public import Chowla.StepDrop.Refilter
public import OAI.Combinatorics.Progressions.Estimates.NativeCentralSeed
public import OAI.Combinatorics.Progressions.Lattices.PhysicalSubboxResidueSlice

/-! # Quantitative refiltration for one biased vertical nilsequence -/

@[expose] public noncomputable section
set_option autoImplicit false
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators
namespace Chowla.AdaptiveStep
open StepDrop

universe u

def Refiltration (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (η : L →ₗ[ℚ] ℚ) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p →
    (∀ i, rationalLogHeight (η (D.basis i)) ≤ p) →
    (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup (s+1) → ∀ x,
      T.observable (z • x) =
        CircleFourier.character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) *
          T.observable x) →
    Real.exp ((p+C)^C) ≤ H → Real.exp (-p)*H ≤ n →
    Real.exp (-p) ≤ ‖𝔼 x ∈ translatedIntegerBox 0 (fun _ : Unit => n), T.eval x‖ →
    Nonempty (Refilter D T H ((p+C)^C))

end Chowla.AdaptiveStep
