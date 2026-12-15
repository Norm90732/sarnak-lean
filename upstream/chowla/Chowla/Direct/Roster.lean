module

public import Chowla.Direct.Geometry

/-! # A finite list of models with controlled geometry -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- A grid lattice makes the lattice itself recoverable from its scale
and the rational coordinate arrays of the space. -/
structure Grid (s d : ℕ) (q : ℝ) where
  base : Geometry s d
  budget : base.model.GeometryComplexityLE q
  lattice : bchSubgroupCoordinates base.model.basis base.model.lattice =
    scaledIntegerGrid base.model.grid

/-- The grid lattice is recorded explicitly because the rational
bracket and layer arrays alone would not determine it. -/
structure Roster (s : ℕ) (q : ℝ) where
  I : Type 1
  [fin : Fintype I]
  dim : I → ℕ
  space : ∀ i, Geometry s (dim i)
  bound : ∀ i, (space i).model.GeometryComplexityLE q
  grid : ∀ i, bchSubgroupCoordinates (space i).model.basis (space i).model.lattice =
    scaledIntegerGrid (space i).model.grid

namespace Roster

variable {s : ℕ} {q : ℝ} (B : Roster s q)

/-- Exact realization on a member of the list, before any observables
are frozen. -/
def Realizes (u : ℤ → ℂ) : Prop :=
  ∃ i : B.I, ∃ a : (B.space i).Observable q, ∃ g : (B.space i).Orbit,
    Geometry.word a g = u

theorem Realizes.nativeWord {B : Roster s q} {u : ℤ → ℂ}
    (hu : B.Realizes u) : NativeWord s q u := by
  obtain ⟨i,a,g,rfl⟩ := hu
  exact Geometry.native_word a g

end Roster
end Chowla.Direct
