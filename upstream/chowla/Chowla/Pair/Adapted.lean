module

public import OAI.Combinatorics.Progressions.Nilpotent.NiltestBasepointNormalization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold Module

/-- In the product geometry each basis vector carries the weight of the
corresponding basis vector of its own factor. No basis change is needed. -/
theorem adapted {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℚ (L i)] {s : ℕ} {d : ι → ℕ}
    (D : ∀ i, RationalFilteredNilmanifold (L i) s (d i))
    (w : ∀ i, Fin (d i) → ℕ)
    (hw : ∀ i j, (D i).filtration.layer j =
      Submodule.span ℚ ((D i).basis '' {k | j ≤ w i k})) :
    ∃ W : Fin (Fintype.card (Σ i, Fin (d i))) → ℕ, ∀ j, (pi D).filtration.layer j =
      Submodule.span ℚ ((pi D).basis '' {k | j ≤ W k}) := by
  classical
  let e := Fintype.equivFin (Σ i, Fin (d i))
  let W := fun k => w (e.symm k).1 (e.symm k).2
  refine ⟨W, fun j => ?_⟩
  ext x
  rw [Basis.mem_span_image]
  change x ∈ (NilpotentLieFiltration.pi (fun i => (D i).filtration)).layer j ↔ _
  rw [NilpotentLieFiltration.mem_pi_layer]
  have re (k) : (pi D).basis.repr x k =
      (D (e.symm k).1).basis.repr (x (e.symm k).1) (e.symm k).2 := by
    change (productFinBasis D).repr x k = _
    rw [productFinBasis,Basis.repr_reindex_apply,Pi.basis_repr]
  constructor
  · intro h k hk
    have hx := h (e.symm k).1
    rw [hw,Basis.mem_span_image] at hx
    apply hx
    exact Finsupp.mem_support_iff.mpr ((re k) ▸ Finsupp.mem_support_iff.mp hk)
  · intro h i
    rw [hw,Basis.mem_span_image]
    intro k hk
    have ht : (pi D).basis.repr x (e ⟨i,k⟩) ≠ 0 := by
      rw [re,e.symm_apply_apply]
      exact Finsupp.mem_support_iff.mp hk
    have ha : j ≤ W (e ⟨i,k⟩) := h (Finsupp.mem_support_iff.mpr ht)
    unfold W at ha
    rw [e.symm_apply_apply] at ha
    exact ha

end Chowla.Pair
