module

public import Chowla.Levels.Application

/-! # Averaging and selecting disjoint prime bands in §A.17

The same exact identity handles selection in the first prime range and
the upper bound on averaging over the second range.
-/

@[expose] public section
noncomputable section
open Function
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic
open Band

variable {ι : Type*}

/-- A decomposition with positive reciprocal mass in each band. -/
structure Partition (A : Finset ℕ) (s : Finset ι) (P : ι → Finset ℕ) : Prop where
  nonempty : s.Nonempty
  disjoint : Set.PairwiseDisjoint (↑s) P
  cover : s.biUnion P = A
  positive : ∀ i ∈ s, 0 < mass (P i)

/-- Harmonic pairing after inserting one normalized prime-divisor mark. -/
def marked (P : Finset ℕ) (f : ℕ → ℝ) (a : ℕ → ℂ) : ℂ :=
  ip (fun n => ((f n * mark P n : ℝ) : ℂ)) a

namespace Partition

variable {A : Finset ℕ} {s : Finset ι} {P : ι → Finset ℕ}
variable (H : Partition A s P)
include H

theorem mass_eq : mass A = ∑ i ∈ s, mass (P i) := by
  unfold mass
  rw [← H.cover, Finset.sum_biUnion H.disjoint]

theorem mass_positive : 0 < mass A := by
  rw [H.mass_eq]
  exact Finset.sum_pos H.positive H.nonempty

theorem mark_eq (n : ℕ) :
    mass A * mark A n = ∑ i ∈ s, mass (P i) * mark (P i) n := by
  unfold mark
  rw [← mul_assoc, mul_inv_cancel₀ H.mass_positive.ne', one_mul, ← H.cover,
    Finset.sum_biUnion H.disjoint]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, mul_inv_cancel₀ (H.positive i hi).ne', one_mul]

theorem marked_eq (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) :
    (mass A:ℂ) * marked A f a = ∑ i ∈ s, (mass (P i):ℂ) * marked (P i) f a := by
  classical
  let S := (show (support a).Finite from ha).toFinset
  have hs (n : ℕ) (hn : n ∉ S) : a n = 0 := by simpa [S] using hn
  have hf (R : Finset ℕ) : marked R f a =
      ∑ n ∈ S, ((f n * mark R n : ℝ) : ℂ) * conj (a n) / (n:ℂ) :=
    tsum_eq_sum fun n hn => by simp [hs n hn]
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm (s := s)]
  refine Finset.sum_congr rfl fun n _ => ?_
  have he := congrArg Complex.ofReal (H.mark_eq n)
  simp only [Complex.ofReal_mul, Complex.ofReal_sum] at he
  calc
    _ = (f n:ℂ) * ((mass A : ℂ) * mark A n) * conj (a n) / (n:ℂ) := by push_cast; ring
    _ = _ := by
      rw [he, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring

/-- Selection of a single band whenever the merged real pairing is large. -/
theorem select (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : u ≤ (marked A f a).re) : ∃ i ∈ s, u ≤ (marked (P i) f a).re := by
  by_contra! hn
  have he := congrArg Complex.re (H.marked_eq f ha)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero] at he
  have hb : mass A * u ≤ ∑ i ∈ s, mass (P i) * (marked (P i) f a).re :=
    (mul_le_mul_of_nonneg_left hu H.mass_positive.le).trans_eq he
  rw [H.mass_eq, Finset.sum_mul] at hb
  exact (not_lt_of_ge hb) (Finset.sum_lt_sum_of_nonempty H.nonempty
    fun i hi => mul_lt_mul_of_pos_left (hn i hi) (H.positive i hi))

/-- An upper bound uniform over the bands passes to their merged pairing. -/
theorem merge (f : ℕ → ℝ) {a : ℕ → ℂ} (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖marked (P i) f a‖ ≤ u) : ‖marked A f a‖ ≤ u := by
  apply le_of_mul_le_mul_left _ H.mass_positive
  calc
    _ = ‖(mass A:ℂ) * marked A f a‖ := by
      rw [norm_mul, Complex.norm_of_nonneg H.mass_positive.le]
    _ ≤ ∑ i ∈ s, ‖(mass (P i):ℂ) * marked (P i) f a‖ := by
      rw [H.marked_eq f ha]
      exact norm_sum_le _ _
    _ ≤ ∑ i ∈ s, mass (P i) * u := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [norm_mul, Complex.norm_of_nonneg (H.positive i hi).le]
      exact mul_le_mul_of_nonneg_left (hu i hi) (H.positive i hi).le
    _ = _ := by rw [H.mass_eq, Finset.sum_mul]

omit H in
private theorem marked_F (Q P : Finset ℕ) (j : ℕ) (a : ℕ → ℂ) :
    marked Q (fun n => L n * ν P j n) a =
      ip (fun n => (F P (mark Q) j n : ℂ)) a := by
  unfold marked F
  congr 1
  funext n
  push_cast
  ring

/-- The averaging step at the terminal level with the repeated first-band mark. -/
theorem merge_terminal (Q : Finset ℕ) (J : ℕ) {a : ℕ → ℂ}
    (ha : HasFiniteSupport a) {u : ℝ}
    (hu : ∀ i ∈ s, ‖ip (fun n => (F Q (mark (P i)) J n : ℂ)) a‖ ≤ u) :
    ‖ip (fun n => (F Q (mark A) J n : ℂ)) a‖ ≤ u := by
  rw [← marked_F]
  apply H.merge _ ha
  intro i hi
  rw [marked_F]
  exact hu i hi

/-- Contradict the initial merged-band pairing before any band is selected.
The costs on upper blocks and the lower edges can vary with the band. -/
theorem initial {Q : Finset ℕ} {cost : ι → Cost} {B : ι → ℝ} {J : ℕ} {Z δ z R C : ℝ}
    (hcost : ∀ i ∈ s, CostRules (cost i) (P i))
    (hrange : ∀ i ∈ s, Ranges (P i) Q Z (B i) δ)
    (hlocal : ∀ i ∈ s, LocalEstimates (cost i) (P i) Q J Z (B i) δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : ℕ → ℂ} (hd : InWindow Z 2 d) (hk : ∀ i ∈ s, cost i 1 1 d) :
    (ip (fun n => ((L n * mark A n * mark Q n : ℝ) : ℂ)) d).re < δ / 2 := by
  by_contra! hv
  have hsel : δ / 2 ≤ (marked A (fun n => L n * mark Q n) d).re := by
    convert hv using 3
    unfold marked
    congr 1
    funext n
    push_cast
    ring
  obtain ⟨i,hi,hb⟩ := H.select _ hd.finite hsel
  exact (not_lt_of_ge hb)
    ((hlocal i hi).initial_re (hcost i hi) (hrange i hi) hJ hδ hz hR hC hd (hk i hi))

end Partition
end Chowla.Levels.Harmonic

