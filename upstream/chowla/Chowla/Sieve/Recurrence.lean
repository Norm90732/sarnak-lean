module

public import Chowla.Sieve.RecurrenceCost
public import Chowla.Sieve.Weyl
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Polynomial recurrence on a dyadic band of primes

At each fixed degree the denominator bound and the loss in the
conclusion are polynomial in reciprocal density. The original input
tolerance survives even if it is much smaller than an inverse
polynomial. The only size condition on the prime scale is stated
explicitly. -/

@[expose] public section
noncomputable section
open Filter Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {j P T U V : ℕ}

theorem Recurs.mono (h : Recurs j P T U) (hu : U ≤ V) :
    Recurs j P T V := by
  intro α η hη hv S hs hc hnear
  have he := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hu) hη
  obtain ⟨b, hb, hb', a, ha⟩ := h α η hη (he.trans hv) S hs hc hnear
  exact ⟨b, hb, hb'.trans hu, a, ha.trans (div_le_div_of_nonneg_right he (by positivity))⟩

/-- Main prime recurrence theorem in the single-degree form. -/
theorem prime_recurrence (j : ℕ) (hj : 0 < j) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ α η : ℝ, 0 ≤ η → (T:ℝ)^d*η ≤ 1 →
        ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
          (∀ p ∈ S, Near η (α*(p:ℝ)^j)) →
            ∃ b : ℕ, 0 < b ∧ b ≤ T^d ∧ Near ((T:ℝ)^d*η/(P:ℝ)^j) (b*α) := by
  simpa only [Recurs, Nat.cast_pow] using
    recurrence_of_monomial j hj (fun hd hp hw => monomial_bound hj hd hp hw)

/-- One exponent and one density cutoff suffice for every degree
between 1 and J. -/
theorem prime_recurrence_uniform (J : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ, 2^(T^d) ≤ P →
      ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T (T^d) := by
  induction J with
  | zero => exact ⟨1, by decide, Eventually.of_forall fun _ _ _ _ h h' => by omega⟩
  | succ J ih =>
    obtain ⟨a, ha, hold⟩ := ih
    obtain ⟨b, _, hnew⟩ := recurrence_of_monomial (J+1) (Nat.succ_pos _)
      (fun hd hp hw => monomial_bound (Nat.succ_pos _) hd hp hw)
    refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
    filter_upwards [eventually_gt_atTop 0, hold, hnew] with T ht h1 h2
    intro P hp j hj hj'
    rcases lt_or_eq_of_le hj' with he | rfl
    · have hu := Nat.pow_le_pow_right ht (le_max_left a b)
      exact (h1 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)
        j hj (by omega)).mono hu
    · have hu := Nat.pow_le_pow_right ht (le_max_right a b)
      exact (h2 P ((Nat.pow_le_pow_right (by decide) hu).trans hp)).mono hu

/-- For one coefficient the implication fails on at most a 1/T fraction
of the band. -/
theorem Recurs.exceptional (h : Recurs j P T U) (α η : ℝ) (hη : 0 ≤ η)
    (hu : U*η ≤ 1) :
    ∃ E ⊆ primes P, T*E.card ≤ (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Near η (α*(p:ℝ)^j) →
        ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α) := by
  classical
  let S := (primes P).filter fun p : ℕ => Near η (α*(p:ℝ)^j)
  by_cases hc : (primes P).card ≤ T*S.card
  · refine ⟨∅, empty_subset _, by simp, fun _ _ _ _ => ?_⟩
    exact h α η hη hu S (filter_subset _ _) hc (fun _ hn => (mem_filter.mp hn).2)
  · exact ⟨S, filter_subset _ _, (lt_of_not_ge hc).le,
      fun _ hp he hh => False.elim (he (mem_filter.mpr ⟨hp,hh⟩))⟩

end Chowla.Sieve
