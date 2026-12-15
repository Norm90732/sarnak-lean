module

public import Chowla.Subdirect.Bounded

/-! # Height-controlled subdirect product alternatives -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

variable {ι : Type*} {K : LieSubalgebra ℚ (L × L)} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem Graph.left_top (h : Graph K φ) : (left K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro x _
  exact ⟨⟨(x,φ.symm x),(h _ _).mpr (φ.apply_symm_apply x).symm⟩,rfl⟩

theorem Graph.right_top (h : Graph K φ) : (right K).range.toSubmodule = ⊤ := by
  apply top_unique
  intro y _
  exact ⟨⟨(φ y,y),(h _ _).mpr rfl⟩,rfl⟩

theorem Graph.bounded (hg : Graph K φ) (hH : 1 ≤ H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
      MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  have he (i : ι) : (v i).1 = φ (v i).2 := by
    apply (hg _ _).mp
    change v i ∈ K.toSubmodule
    rw [← h]
    exact Submodule.subset_span (Set.mem_range_self _)
  have hL : Submodule.span ℚ (Set.range (fun i => (v i).1)) = ⊤ :=
    (span_projection v h (LieHom.fst ℚ L L)).trans hg.left_top
  have hR : Submodule.span ℚ (Set.range (fun i => (v i).2)) = ⊤ :=
    (span_projection v h (LieHom.snd ℚ L L)).trans hg.right_top
  constructor
  · apply map_height_of_span e hH _ hR hr
    intro i
    change φ (v i).2 ∈ small e H
    rw [← he i]
    exact hl i
  · apply map_height_of_span e hH _ hL hl
    intro i
    change φ.symm (v i).1 ∈ small e H
    rw [he i, φ.symm_apply_apply]
    exact hr i

theorem input_le_layer_cost (m H n : ℕ) : H ≤ lieCoordinateHeight m H n := by
  refine le_trans ?_ (lieCoordinateHeight_mono_length m H (Nat.zero_le n))
  simp only [lieCoordinateHeight, pow_zero, pow_one]
  omega

def formCost (m H : ℕ) : ℕ := rationalSolveHeight m (lieCoordinateHeight m H 1)

theorem bounded_horizontal (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (h : Generated e U H) (hu : U ⊔ comm L ≠ ⊤) :
    ∃ χ, χ ≠ 0 ∧ Horizontal χ ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (formCost m H) := by
  have hg := (h.mono (input_le_layer_cost m H 1)).sup (layer_generated e hc 1)
  obtain ⟨χ,hχ,hker,hh⟩ := bounded_annihilator (lieCoordinateHeight_pos _ _ _) hg hu
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact ⟨χ,hχ,(horizontal_iff χ).mpr h₂,h₁,hh⟩

/-- The horizontal obstructions and both directions of the graph have
    bounds independent of the size of the supplied spanning family. -/
theorem bounded_alternatives (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (LieAlgebra.center ℚ L) = 1)
    (hH : 1 ≤ H) (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H)
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hl : ∀ i, (v i).1 ∈ small e H) (hr : ∀ i, (v i).2 ∈ small e H) :
    (∃ χ, Obstruction K χ ∧ FormHeight e χ (formCost m H)) ∨
      LeftCenter K ∨ RightCenter K ∨
      ∃ φ, Graph K φ ∧ MapHeight e φ.toLinearEquiv.toLinearMap (mapCost m H) ∧
        MapHeight e φ.symm.toLinearEquiv.toLinearMap (mapCost m H) := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases h₁ : LeftCenter K
      · exact Or.inl h₁
      right
      by_cases h₂ : RightCenter K
      · exact Or.inl h₂
      obtain ⟨φ,hg⟩ := graph_of_abelianization hnil hd hL hR h₁ h₂
      exact Or.inr ⟨φ,hg,hg.bounded hH v h hl hr⟩
    have hgen : Generated e (right K).range.toSubmodule H :=
      Generated.of_span _ (span_projection v h (LieHom.snd ℚ L L)) hr
    obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hR
    exact Or.inl ⟨χ,⟨hχ,hh,Or.inr
      (fun x y hxy => hker ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩
  have hgen : Generated e (left K).range.toSubmodule H :=
    Generated.of_span _ (span_projection v h (LieHom.fst ℚ L L)) hl
  obtain ⟨χ,hχ,hh,hker,hb⟩ := bounded_horizontal hc hgen hL
  exact Or.inl ⟨χ,⟨hχ,hh,Or.inl
    (fun x y hxy => hker ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩,hb⟩

end Chowla.Subdirect
