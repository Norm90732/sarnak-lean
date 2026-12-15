module

public import Chowla.OrbitReduction.Bounded
public import Chowla.OrbitNet.Orbit

/-! # The coefficient reduction input for polynomial wave nets -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

theorem reduction (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    OrbitNet.Reduction F.realification (Γ.map NilpotentLieBCHGroup.realificationHom)
      (e.baseChange ℝ) := by
  obtain ⟨C,hC,h⟩ := exists_bounded_representative F e Γ hl hin
  refine ⟨C,hC,?_⟩
  intro g
  obtain ⟨g',hg',hb⟩ := h (fun _ : Unit => 1) g
  exact ⟨g',fun t => hg' (fun _ => t),hb⟩

end Chowla.OrbitReduction
