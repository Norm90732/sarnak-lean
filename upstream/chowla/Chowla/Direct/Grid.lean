module

public import Chowla.Direct.Roster
public import OAI.Combinatorics.Progressions.Estimates.LinearMapIntegralCover

/-! # Passing every native word to a grid lattice -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

theorem exists_grid (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p →
      let q := p + (p + c)^c
      ∀ u, NativeWord s p u → ∃ d, ∃ D : Grid s d q, ∃ a : D.base.Observable q,
        (fun n : ℤ => a.val.eval (fun _ => n)) = u := by
  obtain ⟨c,hc,hcover⟩ :=
    RationalFilteredNilmanifold.exists_native_integral_model_cover.{0} s
  refine ⟨c,hc,?_⟩
  rintro p hp q _ ⟨d,D,T,hT,hb,rfl⟩
  obtain ⟨B,Λ,hB,hin,hout,_,hΛ,he,hD⟩ := hcover D.model hp hT.1
  let E : Geometry s d := { L := D.L, model := D.model.withLattice Λ B hB hin hout }
  have hE : E.model.GeometryComplexityLE q :=
    hD.mono E.model (le_add_of_nonneg_left hp)
  let G : Grid s d q := ⟨E,hE,he⟩
  let T' := T.onSublattice Λ B hB hin hout hΛ
  have hT' : T'.ComplexityLE q := T.onSublattice_complexity Λ B hB hin hout hΛ
    (hT.mono (le_add_of_nonneg_right (by positivity))) hE
  exact ⟨d,G,⟨T',hT',hb⟩,rfl⟩

end Chowla.Direct
