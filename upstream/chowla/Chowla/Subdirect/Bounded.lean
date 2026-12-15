module

public import Chowla.Subdirect.Height

/-! # Bounded annihilators and bounded maps from bounded generators -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Matrix-entry bound for a linear map in a specified basis. -/
def MapHeight (e : Basis (Fin m) ℚ L) (φ : L →ₗ[ℚ] L) (H : ℕ) : Prop :=
  ∀ i, φ (e i) ∈ small e H

def FormHeight (e : Basis (Fin m) ℚ L) (χ : L →ₗ[ℚ] ℚ) (H : ℕ) : Prop :=
  ∀ i, RationalHeightLE (χ (e i)) H

theorem bounded_annihilator (hH : 1 ≤ H) (h : Generated e U H) (hu : U ≠ ⊤) :
    ∃ χ : L →ₗ[ℚ] ℚ, χ ≠ 0 ∧ U ≤ LinearMap.ker χ ∧ FormHeight e χ (rationalSolveHeight m H) := by
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e hH (fun _ : Fin 1 => U)
    (fun _ _ _ => le_rfl) (fun _ => h)
  have h₀ : 0 < k 0 := by
    by_contra! hn
    exact hu ((he 0).trans (by rw [Nat.eq_zero_of_le_zero hn, basisTail_zero]))
  let i : Fin m := ⟨0,h₀.trans_le (hk 0)⟩
  refine ⟨b.coord i,?_,?_,?_⟩
  · intro hzero
    have ht := DFunLike.congr_fun hzero (b i)
    simp [Basis.coord_apply] at ht
  · intro x hx
    rw [he 0] at hx
    exact hx i h₀
  · have hinv := inverse_basis_entries_height e b hH hb
    rw [Fintype.card_fin] at hinv
    exact fun j => hinv j i

def mapCost (m H : ℕ) : ℕ := (m+1) * (rationalSolveHeight m H * H)^m

theorem map_height_of_basis (e b : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (hb : ∀ i, b i ∈ small e H) (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (b i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  have hinv := inverse_basis_entries_height e b hH hb
  rw [Fintype.card_fin] at hinv
  intro i j
  have hsum := rationalHeightLE_sum (fun t => b.repr (e i) t * e.repr (φ (b t)) j)
    (fun t => (hinv i t).mul (hφ t j))
  rw [Fintype.card_fin] at hsum
  change RationalHeightLE (e.coord j (φ (e i))) _
  rw [← b.sum_repr (e i)]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact hsum

theorem map_height_of_span {ι : Type*} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (v : ι → L) (h : Submodule.span ℚ (Set.range v) = ⊤) (hv : ∀ i, v i ∈ small e H)
    (φ : L →ₗ[ℚ] L) (hφ : ∀ i, φ (v i) ∈ small e H) :
    MapHeight e φ (mapCost m H) := by
  obtain ⟨b,hb⟩ := basis_from_span e _ h
  refine map_height_of_basis e b hH ?_ φ ?_
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hv a
  · intro i
    obtain ⟨a,ha⟩ := hb i
    rw [← ha]
    exact hφ a

theorem span_projection {ι : Type*} {K : LieSubalgebra ℚ (L × L)}
    (v : ι → L × L) (h : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (π : L × L →ₗ⁅ℚ⁆ L) :
    Submodule.span ℚ (Set.range (fun i => π (v i))) = (π.comp K.incl).range.toSubmodule := by
  change Submodule.span ℚ (Set.range (π.toLinearMap ∘ v)) = _
  rw [Set.range_comp, ← Submodule.map_span, h]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨y,hy⟩,rfl⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,y.property,rfl⟩

end Chowla.Subdirect
