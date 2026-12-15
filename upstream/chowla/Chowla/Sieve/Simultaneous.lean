module

public import Chowla.Sieve.Recurrence
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! # One exceptional set for a finite list of coefficients

The list may vary with all scales. The estimates are uniform in its
members and pay only the cardinality of the list. -/

@[expose] public section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {ι : Type*} {P T U J : ℕ}

theorem recurrence_list (I : Finset ι) (j : ι → ℕ) (α η : ι → ℝ)
    (hrec : ∀ i ∈ I, Recurs (j i) P T U)
    (hη : ∀ i ∈ I, 0 ≤ η i) (hu : ∀ i ∈ I, U * η i ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (η i) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U * η i / (P:ℝ)^(j i)) (b * α i) := by
  classical
  choose! E he hm hr using fun i hi =>
    (hrec i hi).exceptional (α i) (η i) (hη i hi) (hu i hi)
  refine ⟨I.biUnion E, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, hp'⟩ := mem_biUnion.mp hp
    exact he i hi hp'
  · calc
      _ ≤ T * ∑ i ∈ I, (E i).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ = ∑ i ∈ I, T * (E i).card := mul_sum _ _ _
      _ ≤ ∑ _i ∈ I, (primes P).card := sum_le_sum hm
      _ = _ := by simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  · intro p hp hbad i hi
    exact hr i hi p hp fun h => hbad (mem_biUnion.mpr ⟨i, hi, h⟩)

/-- Clearing the small scale H in each coefficient changes the final
tolerance to the corresponding power of the product PH. -/
theorem recurrence_dilated (I : Finset ι) (j : ι → ℕ) (α : ι → ℝ)
    (hrec : ∀ n : ℕ, 0 < n → n ≤ J → Recurs n P T U)
    (hj : ∀ i ∈ I, 0 < j i ∧ j i ≤ J)
    {Q H : ℝ} (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ I.card * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → ∀ i ∈ I, Near (Q/H^(j i)) (α i*(p:ℝ)^(j i)) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^(j i)) (b * α i) := by
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsmall (i) (hi : i ∈ I) : U * (Q/H^(j i)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one (by positivity)]
    exact hu.trans (le_self_pow₀ hH (hj i hi).1.ne')
  obtain ⟨E, hs, he, h⟩ := recurrence_list I j α (fun i => Q/H^(j i))
    (fun i hi => hrec _ (hj i hi).1 (hj i hi).2) (fun _ _ => by positivity) hsmall
  refine ⟨E, hs, he, fun p hp hp' i hi hn => ?_⟩
  obtain ⟨b,hb,hb',ht⟩ := h p hp hp' i hi hn
  refine ⟨b,hb,hb',?_⟩
  rw [mul_pow, mul_comm ((P:ℝ)^(j i)), ← div_div, mul_div_assoc]
  exact ht

end Chowla.Sieve
