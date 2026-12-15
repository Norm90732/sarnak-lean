module

public import Chowla.StepDrop.Through
public import Chowla.StepDrop.Transport
public import Chowla.StepDrop.Section
public import Chowla.StepDrop.Outer

/-! # A rational subgroup model for the middle of a biased nilsequence -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The output of graded refiltration, before freezing the outer
factors and taking a quotient. The final constant is kept separate
so lattice normalization is allowed in the factorization. -/
structure Refilter (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  invariant : ∀ z ∈ E.filtration.realification.subgroup (s+1), ∀ x : D.Space,
    T.observable (groupMap D E.filtration φ z • x) = T.observable x
  Y : PolyGroup E.filtration.realification
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  κ : D.RealGroup
  lattice : κ ∈ D.realLattice
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z *
    D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T

end Chowla.StepDrop
