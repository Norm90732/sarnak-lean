module

public import Chowla.Paper.Pigeonhole.Ready
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two sparse families at one matched tag -/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Gram Ladder Levels Levels.Band
open Law (primes mem_primes)

variable {u B H k L : ℕ} {ξ R : ℝ} {s : Finset ℕ}

lemma Ready.separate (hB : 2 ≤ B) : Disjoint (upper u B H ξ k) (lower u B H ξ k) :=
  (dyadic_disjoint (band_subset ..) (band_subset ..)
    (show 2*(2^k*u) ≤ (2^k*u)*B by rw [mul_comm 2 (2^k*u)]; exact Nat.mul_le_mul_left _ hB)).symm

lemma matched_bands (hB : 0 < B) (h : ∀ i ∈ s, Ready u B H ξ R L i) :
    Bands s (upper u B H ξ) (slotWeight ξ) ∧ Bands s (lower u B H ξ) (slotWeight ξ) := by
  constructor
  · exact ⟨fun i hi => (h i hi).dense.prime, fun i hi => (h i hi).dense.nonempty,
      fun i hi => (h i hi).dense.small,
      family_disjoint _ (u*B) (fun i hi => by rw [← mul_assoc]; exact (h i hi).dense.subset),
      fun i hi => (h i hi).dense.lower_weight (h i hi).kpos (h i hi).slope⟩
  · refine ⟨fun i hi => (h i hi).dense'.prime, fun i hi => (h i hi).dense'.nonempty,
      fun i hi => (h i hi).dense'.small,
      family_disjoint _ u (fun i hi => (h i hi).dense'.subset), ?_⟩
    intro i hi
    refine (h i hi).dense'.lower_weight (h i hi).kpos (le_trans ?_ (h i hi).slope)
    exact Real.log_le_log (Nat.cast_pos.mpr (h i hi).dense'.x_pos) (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ hB))

lemma matched_auxiliary (hB : 0 < B) (h : ∀ i ∈ s, Ready u B H ξ R L i)
    (hr : 128 * oldBound H * log H ≤ R*ξ) :
    Auxiliary s (upper u B H ξ) H R ∧ Auxiliary s (lower u B H ξ) H R := by
  have h₁ (i : ℕ) : 2^i*u ≤ 2^i*u*B := Nat.le_mul_of_pos_right _ hB
  have h₂ (i : ℕ) (hi : i ∈ s) : 2^i*u*B ≤ H :=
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

end Chowla.Paper.Pigeonhole
