module

public import Chowla.Forbidden.Window
public import Chowla.Forbidden.Graph
public import Chowla.Forbidden.Forms

/-! # The horizontal dichotomy on a labelled graph -/

@[expose] public section
noncomputable section
open Finset Module Chowla.Lift Chowla.MarkedGraph
open scoped Classical
namespace Chowla.Forbidden

variable {ι : Type*} [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m d : ℕ}

/-- Either some test holds on many vertices or a small exceptional set
contains every occurrence. The number of tests is bounded by N. -/
private lemma split_tests {α : Type*} (A : Finset α) {N : ℕ} (hN : 0 < N) (hA : A.card ≤ N)
    (g : α → ι → Prop) {Y : ℝ} (hY : 0 ≤ Y) :
    (∃ a ∈ A, ∃ V : Finset ι, Y < 16 * (N:ℝ) * V.card ∧ ∀ i ∈ V, g a i) ∨
    (∃ V : Finset ι, 16 * (V.card:ℝ) ≤ Y ∧ ∀ i ∉ V, ∀ a ∈ A, ¬g a i) := by
  let S (a : α) := univ.filter fun i => g a i
  by_cases hs : ∃ a ∈ A, Y < 16 * (N:ℝ) * (S a).card
  · obtain ⟨a,ha,hy⟩ := hs
    exact .inl ⟨a,ha,S a,hy,fun i hi => (mem_filter.mp hi).2⟩
  push Not at hs
  right
  refine ⟨A.biUnion S,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : 0 < (N:ℝ))
    calc
      _ ≤ (N:ℝ) * (16 * (∑ a ∈ A, ((S a).card:ℝ))) := by
        rw [← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card_biUnion_le) (by norm_num)) (by positivity)
      _ = ∑ a ∈ A, 16 * (N:ℝ) * (S a).card := by rw [← mul_sum]; ring
      _ ≤ ∑ _a ∈ A, Y := sum_le_sum hs
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hY
  exact fun i hi a ha hg => hi (mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ i,hg⟩⟩)

/-- Both orientations are available on the retained graph and both
labels avoid the exceptional set at each endpoint. -/
def Clear (E : Edges ι) (z : ι → ℕ) (e : Basis (Fin m) ℚ L)
    (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ) (d h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms e ⌊K⌋₊,
    ¬Approx d (F χ i) (z i) h K ∧
    ¬Cofactor d (F χ i) (z i) h K Q p ∧
    ¬Cofactor d (F χ i) (z i) h K Q q

/-- Either a common original obstruction occurs on many vertices, or
all cofactor obstructions disappear after a bounded loss of density. -/
theorem dichotomy (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ)
    (e : Basis (Fin m) ℚ L) (F : (L →ₗ[ℚ] ℚ) → ι → ℝ → ℝ)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < h)
    (hc : 32 * (labelBound m ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms e ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound m ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Approx d (F χ i) (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Clear E' z e F d h K Q) := by
  let H := ⌊K⌋₊
  have hN : 0 < formBound m H := by unfold formBound; positivity
  rcases split_tests (forms e H) hN (card_forms e H)
      (fun χ i => Approx d (F χ i) (z i) h K)
      (mul_nonneg hδ a.positions.ypos.le) with h | ⟨V,hv,hx⟩
  · exact .inl h
  right
  choose! B hsize hav using fun i hi =>
    cofactor_exclusion a.positions.primes a.positions.band a.positions.hQ hK hr
      (forms e H) (f := fun χ => F χ i) (hx i hi)
  have hsize' : ∀ i ∉ V, ((B i).card:ℝ) ≤ labelBound m H := by
    intro i hi
    exact Nat.cast_le.mpr ((hsize i hi).trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right H (card_forms e H))))
  obtain ⟨E',hs,hg,he⟩ := prune_outside a hδ V B (by positivity) hv hc hsize'
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  obtain ⟨hi,_,hp,hq,_⟩ := he hm
  obtain ⟨hp',hq'⟩ := hg.positions.labels hm
  exact ⟨hx i hi χ hχ,hav i hi χ hχ p hp' hp,hav i hi χ hχ q hq' hq⟩

end Chowla.Forbidden
