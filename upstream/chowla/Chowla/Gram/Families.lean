module

public import Chowla.Gram.Slot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous admissibility of the two prime families -/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma dyadic_disjoint {P Q : Finset ℕ} {x y : ℕ}
    (hp : P ⊆ primes x) (hq : Q ⊆ primes y) (hxy : 2*x ≤ y) : Disjoint P Q :=
  disjoint_left.mpr fun _ h h' =>
    (mem_primes.mp (hp h)).1.2.not_ge (hxy.trans (mem_primes.mp (hq h')).1.1)

lemma Slot.separate (hB : 2 ≤ B) : Disjoint (first B H ξ k) (second B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2*2^k ≤ 2^k*B by rw [mul_comm 2]; exact Nat.mul_le_mul_left _ hB)).symm

lemma family_disjoint (P : ℕ → Finset ℕ) (B : ℕ)
    (hp : ∀ i ∈ s, P i ⊆ primes (2^i*B)) : Set.PairwiseDisjoint (↑s) P := by
  have he (i j : ℕ) (h : i < j) : 2*(2^i*B) ≤ 2^j*B := by
    rw [← Nat.mul_assoc, ← pow_succ']
    exact Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) h)
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact dyadic_disjoint (hp i hi) (hp j hj) (he i j h)
  · exact (dyadic_disjoint (hp j hj) (hp i hi) (he j i h)).symm

lemma paired_bands (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i) :
    Bands s (first B H ξ) (slotWeight ξ) ∧ Bands s (second B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ B (fun i hi => (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ 1 (fun i hi => by simpa using (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma paired_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Slot B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R*ξ) :
    Auxiliary s (first B H ξ) H R ∧ Auxiliary s (second B H ξ) H R := by
  have h₁ (i : ℕ) : 2^i ≤ 2^i*B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2^i*B ≤ H :=
    (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans (h i hi).below
  constructor
  · refine ⟨fun i hi => (h i hi).dense.reciprocal (h₂ i hi) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr ((h₁ i).trans hlow))
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense.subset hp)).1.2.trans_le (h i hi).below
  · refine ⟨fun i hi => (h i hi).dense'.reciprocal ((h₁ i).trans (h₂ i hi)) hr, ?_, ?_⟩
    · intro i hi p hp
      have hlow := (mem_primes.mp ((h i hi).dense'.subset hp)).1.1
      exact (h i hi).above.trans (Nat.cast_le.mpr hlow)
    · intro i hi p hp
      exact (mem_primes.mp ((h i hi).dense'.subset hp)).1.2.trans_le
        ((Nat.mul_le_mul_left 2 (h₁ i)).trans (h i hi).below)

end Chowla.Gram
