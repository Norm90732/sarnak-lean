module

public import Chowla.Direct.Geometry
public import Chowla.Direct.Projection
public import OAI.Combinatorics.Progressions.Estimates.RealificationModuleTopology
public import OAI.Combinatorics.Progressions.Estimates.ProductOrbitCongruence

/-! # The filtered product manifold and its projections -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Joint

open NilpotentLieFiltration (piRealOrbit piRealOrbit_project_log)

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

abbrev factors (i : ι) := (D i).model

def space : Geometry s (Fintype.card (Σ i, Fin (d i))) := by
  let : FiniteDimensional ℚ (∀ i, (D i).L) :=
    (productFinBasis (factors D)).finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L))
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) :=
    realification_moduleTopology_t2 (productFinBasis (factors D))
  exact { L := ∀ i, (D i).L, model := pi (factors D) }

def projection (i : ι) : (space D).L →ₗ⁅ℚ⁆ (D i).L :=
  liePiEval (M := fun j => (D j).L) i

theorem layers (i : ι) (j : ℕ) (x : (space D).L)
    (hx : x ∈ (space D).model.filtration.layer j) :
    projection D i x ∈ (D i).model.filtration.layer j :=
  (NilpotentLieFiltration.mem_pi_layer (fun a => (D a).model.filtration) j x).mp hx i

def project (i : ι) : (space D).Orbit →* (D i).Orbit :=
  projectOrbit (space D).model.filtration (D i).model.filtration (projection D i) (layers D i)

def combine (g : ∀ i, (D i).Orbit) : (space D).Orbit :=
  piRealOrbit (fun i => (D i).model.filtration) g

theorem project_combine (i : ι) (g : ∀ i, (D i).Orbit) :
    project D i (combine D g) = g i := by
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  exact piRealOrbit_project_log (fun a => (D a).model.filtration) g i

end Joint
end Chowla.Direct
