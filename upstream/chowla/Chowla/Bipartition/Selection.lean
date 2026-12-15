module

public import Chowla.Bipartition.Cut

/-! # Selecting a common rational comparison -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Bipartition
open Lift

variable {α γ : Type*} [Fintype α] {E : Edges α} {C : Finset γ}

/-- An edge can have more than one admissible label. Overlap only
improves the sum of the counts. -/
theorem pigeonhole (E : Edges α) (h : 0 < countEdges E univ univ)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ D : Edges α, D ≤ E ∧
      countEdges E univ univ ≤ C.card * countEdges D univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ D x y → R c x y p q := by
  let G : γ → Edges α :=
    fun c x y => (E x y).filter (fun z => R c x y z.1 z.2)
  have hrow (x y : α) : ((E x y).card:ℝ) ≤ ∑ c ∈ C, ((G c x y).card:ℝ) := by
    have hsub : E x y ⊆ C.biUnion (fun c => G c x y) := by
      rintro ⟨p,q⟩ he
      obtain ⟨c,hc,hp⟩ := hr he
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨he,hp⟩⟩
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hsum : countEdges E univ univ ≤ ∑ c ∈ C, countEdges (G c) univ univ := by
    simp only [countEdges,Nat.cast_sum]
    conv_rhs => rw [sum_comm]
    refine sum_le_sum fun x _ => ?_
    rw [sum_comm]
    exact sum_le_sum fun y _ => hrow x y
  have hn : C.Nonempty := by
    by_contra h₀
    rw [not_nonempty_iff_eq_empty.mp h₀,sum_empty] at hsum
    exact h.not_ge hsum
  obtain ⟨c,hc,hm⟩ := C.exists_max_image (fun d => countEdges (G d) univ univ) hn
  refine ⟨c,hc,G c,fun _ _ => filter_subset ..,hsum.trans ?_,
    fun _ _ _ _ hp => (mem_filter.mp hp).2⟩
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum hm

/-- First fix the common label, then retain the directed crossing and
its mirror. The second alternative reverses both endpoint and labels. -/
theorem directed (h : 0 < countEdges E univ univ)
    (hb : Balanced E) (ho : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → x ≠ y)
    (R : γ → α → α → ℕ → ℕ → Prop)
    (hr : ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c ∈ C, R c x y p q) :
    ∃ c ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      ∀ ⦃x y p q⦄, (p,q) ∈ F x y →
        (σ x = false ∧ σ y = true ∧ R c x y p q) ∨
        (σ y = false ∧ σ x = true ∧ R c y x q p) := by
  obtain ⟨c,hc,D,hD,hd,hp⟩ := pigeonhole E h R hr
  obtain ⟨σ,F,hF,hf,hm,hr⟩ := symmetrize hb hD (fun x y _ _ he => ho (hD x y he))
  refine ⟨c,hc,σ,F,hF,hf,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg C.card)]
  intro x y p q he
  rcases hr he with ⟨ha,hb,hd⟩|⟨ha,hb,hd⟩
  · exact Or.inl ⟨ha,hb,hp hd⟩
  · exact Or.inr ⟨ha,hb,hp hd⟩

end Chowla.Bipartition
