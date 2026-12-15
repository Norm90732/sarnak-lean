module

public import Chowla.Archimedean.Estimate
public import Chowla.Mellin.Basic

/-! # Separation and the Mellin interval budget -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.MarkedGraph.Blocks

variable {X h : ℕ} {V : Finset ℕ} {l r : ℕ → ℕ} {Q K : ℝ}
  (b : Blocks X h (fun x : V => x.val))
include b

theorem endpoints {i : ℕ} (hi : i ∈ V) : X ≤ i ∧ i < 2*X :=
  b.extent ⟨i,hi⟩

theorem separate_windows {i j : ℕ} (hi : i ∈ V) (hj : j ∈ V) (hij : i ≠ j) :
    Disjoint (Ico i (i+h)) (Ico j (j+h)) := by
  have hs : i+100*h ≤ j ∨ j+100*h ≤ i :=
    b.sep ⟨i,hi⟩ ⟨j,hj⟩ (fun e => hij (congrArg Subtype.val e))
  intro t ht ht' n hn
  have h₁ := mem_Ico.mp (ht hn)
  have h₂ := mem_Ico.mp (ht' hn)
  omega

theorem volume (hh : h ≤ X) : V.card*h ≤ 2*X := by
  have hd : Set.PairwiseDisjoint (↑V) (fun i => Ico i (i+h)) :=
    fun _ hi _ hj hij => b.separate_windows hi hj hij
  have hu : V.biUnion (fun i => Ico i (i+h)) ⊆ Ico X (3*X) := by
    intro n hn
    obtain ⟨i,hi,hni⟩ := mem_biUnion.mp hn
    obtain ⟨hi₁,hi₂⟩ := b.endpoints hi
    rw [mem_Ico] at hni ⊢
    omega
  have hcard := card_le_card hu
  rw [card_biUnion hd] at hcard
  simpa [Nat.card_Ico, show 3*X-X = 2*X by omega] using hcard

theorem windows (hh : h ≤ X) (hr : ∀ i ∈ V, i ≤ l i ∧ r i ≤ i+h) :
    Mellin.Windows V (fun i => Ico (l i) (r i)) X := by
  constructor
  · intro i hi j hj hij
    exact Disjoint.mono (Ico_subset_Ico (hr i hi).1 (hr i hi).2)
      (Ico_subset_Ico (hr j hj).1 (hr j hj).2) (b.separate_windows hi hj hij)
  · intro i _
    simpa only [coe_Ico] using (Set.ordConnected_Ico (a := l i) (b := r i))
  · intro i hi n hn
    have h₁ := b.endpoints hi
    have h₂ := hr i hi
    rw [mem_Ico] at hn
    exact ⟨by exact_mod_cast (show X ≤ n by omega),by exact_mod_cast (show n ≤ 3*X by omega)⟩

theorem volume_mul (hh : h ≤ X) (hq : 2 ≤ Q) (hk : K ≤ Q) (hl : Q^20 ≤ h) :
    V.card * Q^5 * K ≤ (X:ℝ) := by
  have h₁ : 2 * (Q^5 * K) ≤ (h:ℝ) := by
    have h₀ : 1 ≤ Q := by linarith
    have h₂ : Q^5*K ≤ Q^6 := by rw [pow_succ Q 5]; gcongr
    calc
      _ ≤ 2*Q^6 := by gcongr
      _ ≤ Q*Q^6 := by gcongr
      _ = Q^7 := (pow_succ' Q 6).symm
      _ ≤ Q^20 := pow_le_pow_right₀ h₀ (by decide)
      _ ≤ _ := hl
  have h₂ : (V.card:ℝ)*h ≤ 2*X := by exact_mod_cast b.volume hh
  linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg V.card)]

end Chowla.MarkedGraph.Blocks
