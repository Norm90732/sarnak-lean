module

public import Chowla.Levels.Marks
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.FiniteSupport.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The exact harmonic recurrence for ordered prime products

Harmonic sums are over the naturals. Division by zero contributes zero,
so the effective domain is precisely the positive integers.
-/

@[expose] public section
noncomputable section
open Function

namespace Chowla.Levels

/-- Real part of the harmonic pairing against a real sequence. -/
def pairing (f : ℕ → ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑' n : ℕ, f n * (a n).re / (n : ℝ)

namespace Band

/-- Signed average of the multiplicative restrictions, with reciprocal weights. -/
def U (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ P, (-weight P p) • a (p*n)

theorem U_eq (P : Finset ℕ) (a : ℕ → ℂ) (n : ℕ) :
    U P a n = -(∑ p ∈ P, weight P p • a (p*n)) := by
  simp [U, Finset.sum_neg_distrib]

theorem finite_U {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {a : ℕ → ℂ} (ha : HasFiniteSupport a) : HasFiniteSupport (U P a) := by
  refine Set.Finite.subset
    (P.finite_toSet.biUnion (fun p h => ha.fun_comp_of_injective
      (show Injective (fun n : ℕ => p*n) from fun _ _ e => Nat.mul_left_cancel (hp p h).pos e)))
    ?_
  intro n hn
  by_contra h
  apply hn
  refine Finset.sum_eq_zero fun p hmem => ?_
  have hz : a (p*n) = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hmem, hne⟩⟩)
  rw [hz, smul_zero]

/-- Substitution at one prime, including its exact harmonic multiplier.
No summability hypothesis is needed for this reindexing. -/
theorem single_prime (P : Finset ℕ) {p : ℕ} (hp : 0 < p) (f : ℕ → ℝ) (a : ℕ → ℂ) :
    (∑' n : ℕ, (if p ∣ n then -(mass P)⁻¹ * f (n/p) else 0) * (a n).re / (n : ℝ)) =
      ∑' n : ℕ, f n * ((-weight P p) • a (p*n)).re / (n : ℝ) := by
  have hinj : Injective (fun m : ℕ => p*m) := fun _ _ e => Nat.mul_left_cancel hp e
  let g (n : ℕ) := (if p ∣ n then -(mass P)⁻¹ * f (n/p) else 0) * (a n).re / (n : ℝ)
  have hs : support g ⊆ Set.range (fun m : ℕ => p*m) := by
    intro n hn
    by_cases hd : p ∣ n
    · obtain ⟨m, rfl⟩ := hd
      exact ⟨m, rfl⟩
    · exact (hn (by simp [g, hd])).elim
  rw [← hinj.tsum_eq hs]
  refine tsum_congr fun n => ?_
  simp only [g, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left n hp, Nat.cast_mul,
    Complex.smul_re, smul_eq_mul, weight, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_pairing (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    Summable fun n : ℕ => f n * (a n).re / (n : ℝ) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [hz])

/-- Removing one coordinate gives the exact recurrence at every order
with any supplementary weight invariant under the selected primes. -/
theorem recurrence_invariant {P : Finset ℕ} {W : ℕ → ℝ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hw : ∀ p ∈ P, ∀ n, W (p*n) = W n)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P W (j+1)) a = pairing (F P W j) (U P a) := by
  have hr (p : ℕ) (hmem : p ∈ P) :
      Summable fun n : ℕ => F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) := by
    have hinj : Injective (fun n : ℕ => p*n) := fun _ _ e => Nat.mul_left_cancel (hp p hmem).pos e
    have hfin : HasFiniteSupport fun n : ℕ => (-weight P p) • a (p*n) :=
      HasFiniteSupport.smul_right (fun _ => -weight P p) (ha.fun_comp_of_injective hinj)
    exact summable_pairing _ hfin
  let f (p n : ℕ) := if p ∣ n then -(mass P)⁻¹ * F P W j (n/p) else 0
  have hl (p : ℕ) (_ : p ∈ P) :
      Summable fun n : ℕ => f p n * (a n).re / (n : ℝ) := summable_pairing _ ha
  calc
    _ = ∑' n : ℕ, ∑ p ∈ P, f p n * (a n).re / (n : ℝ) := by
      refine tsum_congr fun n => ?_
      simp only [F_succ hp hw, f, Finset.sum_mul, Finset.sum_div]
    _ = ∑ p ∈ P, ∑' n : ℕ, f p n * (a n).re / (n : ℝ) :=
      Summable.tsum_finsetSum hl
    _ = ∑ p ∈ P, ∑' n : ℕ, F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) :=
      Finset.sum_congr rfl fun p hmem => single_prime P (hp p hmem).pos _ _
    _ = ∑' n : ℕ, ∑ p ∈ P, F P W j n * ((-weight P p) • a (p*n)).re / (n : ℝ) :=
      (Summable.tsum_finsetSum hr).symm
    _ = _ := by
      refine tsum_congr fun n => ?_
      simp only [U, Complex.re_sum, Finset.mul_sum, Finset.sum_div]

/-- The exact identity (E:rec) for the two disjoint prime bands of §A.17. -/
theorem recurrence {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q)
    (j : ℕ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    pairing (F P (mark Q) (j+1)) a = pairing (F P (mark Q) j) (U P a) :=
  recurrence_invariant hp (fun _ hmem => mark_mul hp hq hd hmem) j ha

end Band
end Chowla.Levels

