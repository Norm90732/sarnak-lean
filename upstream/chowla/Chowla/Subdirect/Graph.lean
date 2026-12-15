module

public import Chowla.Subdirect.Kernel

/-! # The obstruction trichotomy and the rational graph -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

variable {K : LieSubalgebra ℚ (L × L)}

/-- The automorphism sends the second projection to the first. -/
def Graph (K : LieSubalgebra ℚ (L × L)) (φ : L ≃ₗ⁅ℚ⁆ L) : Prop :=
  ∀ x y, (x,y) ∈ K ↔ x = φ y

theorem graph_of_surjective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (hR : Function.Surjective (right K))
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ := by
  let e := LieEquiv.ofBijective (left K) ⟨left_injective K hnil hd hR hr,hL⟩
  let d := LieEquiv.ofBijective (right K) ⟨right_injective K hnil hd hL hl,hR⟩
  refine ⟨d.symm.trans e,?_⟩
  intro x y
  constructor
  · intro hxy
    let u : K := ⟨(x,y),hxy⟩
    change e u = e (d.symm (d u))
    rw [d.symm_apply_apply]
  · intro he
    have h1 : (d.symm y).val.1 = x := he.symm
    have h2 : (d.symm y).val.2 = y := d.apply_symm_apply y
    rw [← show (d.symm y).val = (x,y) from Prod.ext h1 h2]
    exact (d.symm y).property

theorem Graph.unique {φ ψ : L ≃ₗ⁅ℚ⁆ L} (hφ : Graph K φ) (hψ : Graph K ψ) : φ = ψ := by
  apply LieEquiv.ext
  intro y
  exact (hψ _ _).mp ((hφ _ _).mpr rfl)

theorem surjective_of_abelianization {M : Type*} [LieRing M] [LieAlgebra ℚ M]
    (hnil : layer L s = ⊥) (g : M →ₗ⁅ℚ⁆ L) (h : g.range.toSubmodule ⊔ comm L = ⊤) :
    Function.Surjective g := by
  intro x
  exact (g.mem_range x).mp (by rw [subalgebra_eq_top hnil g.range h]; trivial)

theorem graph_of_abelianization (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : (left K).range.toSubmodule ⊔ comm L = ⊤)
    (hR : (right K).range.toSubmodule ⊔ comm L = ⊤)
    (hl : ¬ LeftCenter K) (hr : ¬ RightCenter K) :
    ∃ φ : L ≃ₗ⁅ℚ⁆ L, Graph K φ :=
  graph_of_surjective hnil hd (surjective_of_abelianization hnil _ hL)
    (surjective_of_abelianization hnil _ hR) hl hr

/-- A horizontal form killing one of the two projected subalgebras. -/
def Obstruction (K : LieSubalgebra ℚ (L × L)) (χ : L →ₗ[ℚ] ℚ) : Prop :=
  χ ≠ 0 ∧ Horizontal χ ∧
    ((∀ x y, (x,y) ∈ K → χ x = 0) ∨ (∀ x y, (x,y) ∈ K → χ y = 0))

theorem alternatives (hnil : layer L s = ⊥) (hd : Module.finrank ℚ (center ℚ L) = 1)
    (K : LieSubalgebra ℚ (L × L)) :
    (∃ χ, Obstruction K χ) ∨ LeftCenter K ∨ RightCenter K ∨ ∃ φ, Graph K φ := by
  by_cases hL : (left K).range.toSubmodule ⊔ comm L = ⊤
  · by_cases hR : (right K).range.toSubmodule ⊔ comm L = ⊤
    · right
      by_cases hl : LeftCenter K
      · exact Or.inl hl
      right
      by_cases hr : RightCenter K
      · exact Or.inl hr
      exact Or.inr (graph_of_abelianization hnil hd hL hR hl hr)
    obtain ⟨χ,hχ,hker⟩ := separating_form _ hR
    obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
    exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inr
      (fun x y hxy => h₁ ((right K).mem_range_self ⟨(x,y),hxy⟩))⟩
  obtain ⟨χ,hχ,hker⟩ := separating_form _ hL
  obtain ⟨h₁,h₂⟩ := sup_le_iff.mp hker
  exact Or.inl ⟨χ,hχ,(horizontal_iff χ).mpr h₂,Or.inl
    (fun x y hxy => h₁ ((left K).mem_range_self ⟨(x,y),hxy⟩))⟩

end Chowla.Subdirect
