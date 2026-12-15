module

public import Chowla.Subdirect.Graph
public import OAI.Combinatorics.Progressions.Estimates.ImageRepresentatives
public import OAI.Combinatorics.Progressions.Linear.AdaptedBasisGeometry

/-! # Bounded spanning sets and adapted rational bases -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- Vectors whose coordinates have bounded numerator and denominator. -/
def small (e : Basis (Fin m) ℚ L) (H : ℕ) : Set L :=
  {x | ∀ i, RationalHeightLE (e.repr x i) H}

/-- A bounded family of generators suffices, with no bound on its cardinality. -/
def Generated (e : Basis (Fin m) ℚ L) (U : Submodule ℚ L) (H : ℕ) : Prop :=
  Submodule.span ℚ (small e H ∩ (U : Set L)) = U

theorem Generated.of_span {ι : Type*} (v : ι → L)
    (h : Submodule.span ℚ (Set.range v) = U) (hv : ∀ i, v i ∈ small e H) :
    Generated e U H := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨hv i, by rw [← h]; exact Submodule.subset_span (Set.mem_range_self i)⟩

theorem Generated.mono {F : ℕ} (h : Generated e U H) (hle : H ≤ F) :
    Generated e U F := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) ?_
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun x hx => ⟨fun i => (hx.1 i).mono hle, hx.2⟩

theorem Generated.subset (h : Generated e U H) (hle : U ≤ V) :
    U ≤ Submodule.span ℚ (small e H ∩ (V : Set L)) := by
  conv_lhs => rw [← h]
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hle hx.2⟩

theorem Generated.sup (h : Generated e U H) (g : Generated e V H) :
    Generated e (U ⊔ V) H :=
  le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2)
    (sup_le (h.subset le_sup_left) (g.subset le_sup_right))

theorem span_small (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H) :
    Submodule.span ℚ (small e H) = ⊤ := by
  apply top_unique
  rw [← e.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  exact fun j => (basis_repr_height_one e i j).mono hH

theorem layer_generated (e : Basis (Fin m) ℚ L)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) (n : ℕ) :
    Generated e (layer L n).toSubmodule (lieCoordinateHeight m H n) := by
  obtain ⟨r,_,v,hv,hb⟩ := exists_bounded_layer_spanning e hc n
  rw [Fintype.card_fin] at hb
  exact Generated.of_span v hv hb

theorem bounded_flag {n : ℕ} (e : Basis (Fin m) ℚ L) (hH : 1 ≤ H)
    (P : Fin n → Submodule ℚ L) (hP : Antitone P) (h : ∀ i, Generated e (P i) H) :
    ∃ (b : Basis (Fin m) ℚ L) (k : Fin n → ℕ),
      (∀ j, b j ∈ small e H) ∧ (∀ i, k i ≤ m) ∧ ∀ i, P i = basisTail b (k i) := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set P hP (small e H) (span_small e hH) h
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,w,hw,_,hb,he⟩ := hf
  exact ⟨b, fun i => weightCut w i.val,hb,fun _ => weightCut_le _ _,
    fun i => (he i).trans (span_weight_gt_eq_basisTail b w hw i.val)⟩

/-- Any spanning family contains a basis. -/
theorem basis_from_span (e : Basis (Fin m) ℚ L) (S : Set L)
    (hS : Submodule.span ℚ S = ⊤) :
    ∃ b : Basis (Fin m) ℚ L, ∀ j, b j ∈ S := by
  let : FiniteDimensional ℚ L := e.finiteDimensional_of_finite
  have hf := exists_sorted_flag_basis_from_spanning_set (fun _ : Fin 0 => (⊤ : Submodule ℚ L))
    (fun _ _ _ => le_rfl) S hS (fun i => Fin.elim0 i)
  rw [finrank_eq_card_basis e, Fintype.card_fin] at hf
  obtain ⟨b,_,_,_,hb,_⟩ := hf
  exact ⟨b,hb⟩

end Chowla.Subdirect
