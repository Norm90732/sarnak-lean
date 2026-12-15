module

public import Chowla.MarkedGraph.Graph
public import Chowla.Lift.Arcs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing forbidden labels from the actual graph of tests -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ : ℝ}

private def banned (E : Edges ι) (B : ι → Finset ℕ) : Finset (Arc ι) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ B x ∨ a.2.2 ∈ B x).image (Prod.mk x)

private lemma mem_banned {x y : ι} {p q : ℕ} {B : ι → Finset ℕ} :
    (x,y,p,q) ∈ banned E B ↔ (p,q) ∈ E x y ∧ (p ∈ B x ∨ q ∈ B x) := by
  simp [banned]

private lemma banned_bound (a : Labelling E U) (B : ι → Finset ℕ) :
    ((banned E B).card : ℝ) ≤ 2 * (∑ i, ((B i).card : ℝ)) * U.card := by
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,mul_sum,sum_mul]
  refine sum_le_sum fun x _ => ?_
  refine (Nat.cast_le.mpr card_image_le).trans ?_
  let S := (row E univ x).filter fun a => a.2.1 ∈ B x ∨ a.2.2 ∈ B x
  have hle := a.delete_cost univ x (B x) (B x) false S
    (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
  apply (Nat.cast_le.mpr hle).trans
  simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
  exact le_rfl

/-- A weighted cost bound suffices. This allows a few vertices to lose
every label, while all other vertices lose only the exceptional ones. -/
theorem prune (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (B : ι → Finset ℕ)
    (hb : 8 * (∑ i, ((B i).card : ℝ)) ≤ δ * height X h * U.card) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let D := banned E B
  have hsub := remove_le E D
  refine ⟨remove E D,hsub,⟨a.positions.sub hsub,a.balanced.remove D,?_,?_,?_⟩,?_⟩
  · have hc := banned_bound a.positions.labelling B
    have hd := remove_cost E D
    have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) U.card)
    change (D.card : ℝ) ≤ _ at hc
    linarith only [a.dense,hc,hd,he]
  · exact fun _ _ _ _ he => a.off (hsub _ _ he)
  · intro i l p q he
    have hq := a.positions.qpos
    exact (mul_le_mul_of_nonneg_right (half_le_self hδ)
      (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (a.large (hsub _ _ he))
  intro i l p q he
  obtain ⟨he',h₁,h₂⟩ := mem_remove.mp he
  have hx : ¬(p ∈ B i ∨ q ∈ B i) := fun hx => h₁ (mem_banned.mpr ⟨he',hx⟩)
  have hy : ¬(q ∈ B l ∨ p ∈ B l) := fun hy => h₂ (mem_banned.mpr ⟨a.balanced he',hy⟩)
  exact ⟨(not_or.mp hx).1,(not_or.mp hx).2,not_or.mp hy⟩

/-- Delete both directions at an exceptional set V and both labels at
both endpoints everywhere else. Cost is polynomial in the label bound. -/
theorem prune_outside (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (V : Finset ι) (B : ι → Finset ℕ) {K : ℝ} (hK : 0 ≤ K)
    (hv : 16 * (V.card : ℝ) ≤ δ * height X h)
    (hk : 32 * K ≤ δ * U.card)
    (hb : ∀ i ∉ V, ((B i).card : ℝ) ≤ K) :
    ∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      ∀ ⦃i l p q⦄, (p,q) ∈ E' i l → i ∉ V ∧ l ∉ V ∧
        p ∉ B i ∧ q ∉ B i ∧ q ∉ B l ∧ p ∉ B l := by
  let C (i : ι) := if i ∈ V then U else B i
  have hc : (∑ i, ((C i).card : ℝ)) ≤ V.card * (U.card : ℝ) +
      (univ : Finset ι).card * K := by
    calc
      _ ≤ ∑ i, ((if i ∈ V then (U.card : ℝ) else 0) + K) := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : i ∈ V
        · simpa only [C,ite_eq_left hi] using le_add_of_nonneg_right (a := (U.card : ℝ)) hK
        simpa only [C,ite_eq_right hi,zero_add] using hb i hi
      _ = _ := by
        rw [sum_add_distrib,← sum_filter]
        simp
  have hmass : 8 * (∑ i, ((C i).card : ℝ)) ≤ δ * height X h * U.card := by
    have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) U.card)
    have h₂ := mul_le_mul_of_nonneg_right hk a.positions.ypos.le
    have h₃ := mul_le_mul_of_nonneg_right (a.positions.card_bound univ) hK
    linarith only [hc,h₁,h₂,h₃]
  obtain ⟨E',hs,ha,he⟩ := prune a hδ C hmass
  refine ⟨E',hs,ha,?_⟩
  intro i l p q hm
  have ht := he hm
  obtain ⟨hp,hq⟩ := ha.positions.labels hm
  have hi : i ∉ V := fun hi => ht.1 (by simpa only [C,ite_eq_left hi] using hp)
  have hl : l ∉ V := fun hl => ht.2.2.1 (by simpa only [C,ite_eq_left hl] using hq)
  exact ⟨hi,hl,by simpa only [C,ite_eq_right hi,ite_eq_right hl] using ht⟩

end Chowla.Forbidden
