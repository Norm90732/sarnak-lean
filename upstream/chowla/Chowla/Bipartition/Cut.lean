module

public import Chowla.Lift.Kernel
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! # A bipartition keeping directed comparisons -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α : Type*} {E : Edges α} {x y : α} {p q : ℕ}

def forward (σ : α → Bool) (E : Edges α) : Edges α :=
  fun x y => if σ x = false ∧ σ y = true then E x y else ∅

theorem mem_forward {σ : α → Bool} :
    (p,q) ∈ forward σ E x y ↔ σ x = false ∧ σ y = true ∧ (p,q) ∈ E x y := by
  unfold forward
  split <;> simp_all

private def toggle (x : α) : Equiv.Perm (α → Bool) where
  toFun f i := if i = x then !(f i) else f i
  invFun f i := if i = x then !(f i) else f i
  left_inv f := by funext i; by_cases h : i=x <;> simp [h]
  right_inv f := by funext i; by_cases h : i=x <;> simp [h]

private theorem toggle_eval (x i : α) (f : α → Bool) :
    toggle x f i = if i = x then !(f i) else f i := rfl

variable [Fintype α]

private theorem average_pair (E : Edges α) (x y : α)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    (∑ _σ : α → Bool, ((E x y).card : ℝ)) =
      4 * ∑ σ : α → Bool, ((forward σ E x y).card : ℝ) := by
  by_cases he : x=y
  · have h₀ : E x y = ∅ := eq_empty_iff_forall_notMem.mpr fun ⟨p,q⟩ hp => hoff hp he
    simp [forward,h₀]
  let f (σ : α → Bool) : ℝ := (forward σ E x y).card
  have ht (σ : α → Bool) :
      ((E x y).card:ℝ) =
        f σ + f (toggle x σ) + f (toggle y σ) + f (toggle x (toggle y σ)) := by
    cases hx : σ x <;> cases hy : σ y <;>
      simp [f,forward,toggle_eval,hx,hy,he,Ne.symm he]
  have h₁ := Equiv.sum_comp (toggle x) f
  have h₂ := Equiv.sum_comp (toggle y) f
  have h₃ := Equiv.sum_comp (toggle y) (fun σ => f (toggle x σ))
  change (∑ σ, f (toggle x (toggle y σ))) = ∑ σ, f (toggle x σ) at h₃
  rw [sum_congr rfl (fun σ _ => ht σ),sum_add_distrib,sum_add_distrib,sum_add_distrib]
  change (∑ σ, f σ) + _ + _ + _ = 4 * ∑ σ, f σ
  linarith

theorem exists_forward (E : Edges α) (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y) :
    ∃ σ : α → Bool, countEdges E univ univ ≤ 4 * countEdges (forward σ E) univ univ := by
  have havg : (∑ _σ : α → Bool, countEdges E univ univ) =
      ∑ σ : α → Bool, 4 * countEdges (forward σ E) univ univ := by
    simp only [countEdges,Nat.cast_sum,mul_sum]
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    conv_lhs => rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← mul_sum]
    exact average_pair E x y hoff
  obtain ⟨σ,_,hσ⟩ := exists_le_of_sum_le univ_nonempty havg.le
  exact ⟨σ,hσ⟩

/-- Reverse the comparison and swap the labels on the return edge. -/
def mirror (D : Edges α) : Edges α :=
  fun x y => D x y ∪ (D y x).image Prod.swap

omit [Fintype α] in
theorem mem_mirror : (p,q) ∈ mirror E x y ↔ (p,q) ∈ E x y ∨ (q,p) ∈ E y x := by
  rw [mirror,mem_union]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    obtain ⟨⟨u,v⟩,hu,e⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (v,u) = (p,q) from e)
    exact Or.inr hu
  rintro (h|h)
  · exact Or.inl h
  exact Or.inr (mem_image_of_mem Prod.swap h)

omit [Fintype α] in
theorem mirror_balanced (E : Edges α) : Balanced (mirror E) := by
  intro i j a b h
  exact mem_mirror.mpr (mem_mirror.mp h).symm

omit [Fintype α] in
theorem mirror_le {D : Edges α} (h : D ≤ E) (hb : Balanced E) : mirror D ≤ E := by
  rintro i j ⟨p,q⟩ h'
  rcases mem_mirror.mp h' with he|he
  · exact h _ _ he
  · exact hb (h _ _ he)

theorem doubled (E : Edges α) (σ : α → Bool) :
    countEdges (mirror (forward σ E)) univ univ = 2 * countEdges (forward σ E) univ univ := by
  have h (x y : α) : (mirror (forward σ E) x y).card =
      (forward σ E x y).card + (forward σ E y x).card := by
    have hd : Disjoint (forward σ E x y) ((forward σ E y x).image Prod.swap) := by
      refine disjoint_left.mpr ?_
      rintro ⟨p,q⟩ hf hb
      obtain ⟨⟨u,v⟩,hg,_⟩ := mem_image.mp hb
      have ht := mem_forward.mp hf
      have ht' := mem_forward.mp hg
      simp [ht.1] at ht'
    rw [mirror,card_union_of_disjoint hd,card_image_of_injective _ Prod.swap_injective]
  simp only [countEdges,h,sum_add_distrib,Nat.cast_add,two_mul]
  rw [sum_comm (f := fun x y => (forward σ E y x).card)]

/-- There is a balanced subgraph made entirely of the retained directed
edges and their inverses. Its total count is at least half the directed
count before cutting. -/
theorem symmetrize {D : Edges α} (hb : Balanced E) (hs : D ≤ E)
    (hoff : ∀ ⦃x y p q⦄, (p,q) ∈ D x y → x ≠ y) :
    ∃ σ : α → Bool, ∃ E' : Edges α, E' ≤ E ∧ Balanced E' ∧
      countEdges D univ univ ≤ 2 * countEdges E' univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
        (σ x = false ∧ σ y = true ∧ (p,q) ∈ D x y) ∨
        (σ y = false ∧ σ x = true ∧ (q,p) ∈ D y x) := by
  obtain ⟨σ,hσ⟩ := exists_forward D hoff
  have hf : forward σ D ≤ D := by
    rintro x y ⟨p,q⟩ hxy
    exact (mem_forward.mp hxy).2.2
  refine ⟨σ,_,mirror_le (hf.trans hs) hb,mirror_balanced _,?_,?_⟩
  · rw [doubled]
    linarith
  · intro x y p q h
    exact (mem_mirror.mp h).imp mem_forward.mp mem_forward.mp

end Chowla.Bipartition
