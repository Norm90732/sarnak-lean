module

public import Chowla.Combine.Family

/-! # Choosing one suffix and reducing to the prefix estimates

The choice can change the prime scale, the lengths, and the record
alphabets. The prefix average is taken before making this choice.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Combine
open Law

/-- Data at a candidate suffix, with a declared bound on the weighted
row fitting error. The prefix family includes all prefix choices. -/
def Candidate (u : Cut) (ε : ℝ) (N : ℕ) (e : ℝ) : Prop :=
  ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
  ∃ (β : Type) (ι : β → Type) (_ : Fintype β) (_ : ∀ b, Fintype (ι b))
    (A : Prefix.Family β ι P) (B : ℝ) (σ : β → Type) (_ : ∀ b, Fintype (σ b))
    (R : Records A B σ) (F : ℕ) (Q t : ℝ) (Y : Obs),
    R.Inputs u ε K F Q t Y ∧ R.meanBefore u Y ≤ e

/-- One common suffix giving enough accuracy for all prefixes together. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, Candidate u ε N (ε^2/8192)

variable {u : Cut} {ε : ℝ} {N : ℕ}

theorem Candidate.select {δ : Type*} [Fintype δ] (w e : δ → ℝ)
    (hw : ∀ d, 0 ≤ w d) (h1 : ∑ d, w d = 1)
    (h : ∀ d, Candidate u ε N (e d)) (havg : ∑ d, w d * e d ≤ ε^2/8192) :
    Candidate u ε N (ε^2/8192) := by
  have hne : (univ : Finset δ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty.mp hne, sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨d, _, hd⟩ := exists_min_image univ e hne
  have hmin : e d ≤ ε^2/8192 := by
    calc
      _ = ∑ i, w i * e d := by rw [← sum_mul, h1, one_mul]
      _ ≤ _ := (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hd i hi) (hw i)).trans havg
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h d
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he.trans hmin⟩

/-- The input with one weighted mean over suffixes suffices. -/
theorem supply_of_mean (h : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ (δ : Type) (_ : Fintype δ) (w e : δ → ℝ),
      (∀ d, 0 ≤ w d) ∧ (∑ d, w d = 1) ∧
      (∀ d, Candidate u ε N (e d)) ∧ ∑ d, w d * e d ≤ ε^2/8192) : Supply u := by
  intro ε hε N
  obtain ⟨δ,hδ,w,e,hw,h1,hd,havg⟩ := h ε hε N
  exact Candidate.select w e hw h1 hd havg

theorem prefix_supply (h : Supply u) : Prefix.Supply u := by
  intro ε hε N
  obtain ⟨P,K,hP,hK,β,ι,hβ,hι,A,B,σ,hσ,R,F,Q,t,Y,hi,he⟩ := h ε hε N
  have ready : R.Ready u ε K F Q t Y := ⟨hi,he⟩
  obtain ⟨C,D,est⟩ := ready.estimates hε
  exact ⟨P,K,hP,hK,β,ι,hβ,hι,A,F,t,Y,C,D,est⟩

/-- The prime-row estimates yield a common small sliding dictionary. -/
theorem recovery (h : Supply u) : Law.Recovery u :=
  Prefix.recovery (prefix_supply h)

end Chowla.Combine
