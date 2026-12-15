module

public import Chowla.Swap.Moments
public import Chowla.Swap.Pairs
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mean absolute errors of the two prime counts

The first count uses the prefix of length bX. The second count uses
the longer prefix of length 2bX and its own center. The reciprocal
mass of the first coordinates suffices for both error bounds.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ)

/-- Mean absolute error of a count of distinct prime divisors. -/
theorem I_prime_deviation_le (a : Finset ℕ) (ha : ∀ p ∈ a, p.Prime) :
    I u b (fun _ n => |(∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) -
      (∑ p ∈ a, (p : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ p ∈ a, (p : ℝ)⁻¹) := by
  rcases a.eq_empty_or_nonempty with h | h
  · subst a
    simp
  let μ := ∑ p ∈ a, (p : ℝ)⁻¹
  have hμ : 0 < μ := sum_pos (fun p hp => inv_pos.mpr (Nat.cast_pos.mpr (ha p hp).pos)) h
  let f : Obs := fun _ n => (∑ p ∈ a, if p ∣ n then (1 : ℝ) else 0) - μ
  have hf : Bdd f := (bdd_dvd_count a).sub (bdd_const μ)
  have hs := Real.sq_sqrt hμ.le
  have hpoint (X n : ℕ) : 2 * √μ * |f X n| ≤ (f X n)^2 + μ := by
    have hsq := sq_nonneg (√μ - |f X n|)
    rw [sub_sq, hs, sq_abs] at hsq
    linarith only [hsq]
  have hi := I_mono u b ((bdd_const (2 * √μ)).mul hf.abs) (hf.sq.add (bdd_const μ)) hpoint
  rw [I_const_mul u b _ hf.abs, I_add u b hf.sq (bdd_const μ), I_const] at hi
  have hv : I u b (fun X n => (f X n)^2) ≤ b * μ := I_prime_variance_le u b a ha
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.mpr hμ))
  calc
    _ ≤ b * μ + b * μ := hi.trans (add_le_add_left hv _)
    _ = 2 * √μ * ((b : ℝ) * √μ) := by
      calc
        _ = 2 * (b : ℝ) * μ := by ring
        _ = 2 * (b : ℝ) * (√μ)^2 := by rw [hs]
        _ = _ := by ring

/-- Injective labels can be summed over their original index set. -/
theorem I_prime_deviation_indexed {α : Type*} (s : Finset α) (r : α → ℕ)
    (hr : Set.InjOn r (s : Set α)) (hp : ∀ i ∈ s, (r i).Prime) :
    I u b (fun _ n => |(∑ i ∈ s, if r i ∣ n then (1 : ℝ) else 0) -
      (∑ i ∈ s, (r i : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ i ∈ s, (r i : ℝ)⁻¹) := by
  have hp' : ∀ p ∈ s.image r, p.Prime := by
    intro p h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hp i hi
  simpa only [sum_image hr] using I_prime_deviation_le u b (s.image r) hp'

theorem pair_images_injective (s : Finset (ℕ × ℕ))
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    Set.InjOn Prod.fst (s : Set (ℕ × ℕ)) ∧ Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
  constructor
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.1 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])
  · intro a ha c hc he
    by_contra hne
    exact disjoint_left.mp (hd a ha c hc hne) (show a.2 ∈ ({a.1, a.2} : Finset ℕ) by simp)
      (by simp [he])

/-- The reciprocal mass of the second coordinates is bounded by that of the first. -/
theorem pair_mass_le (s : Finset (ℕ × ℕ)) (hp : ∀ a ∈ s, 0 < a.1 ∧ a.1 ≤ a.2) :
    (∑ a ∈ s, (a.2 : ℝ)⁻¹) ≤ ∑ a ∈ s, (a.1 : ℝ)⁻¹ := by
  refine sum_le_sum fun a ha => ?_
  simpa only [one_div] using one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (hp a ha).1 : (0 : ℝ) < a.1) (Nat.cast_le.mpr (hp a ha).2)

/-- Simultaneous deviation estimates for the two counts of a prime matching. -/
theorem pair_deviation_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) :
    I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
    I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨hfst, hsnd⟩ := pair_images_injective s hd
  have hm := pair_mass_le s (fun a ha => ⟨(hs a ha).1.pos, (hs a ha).2.2.2.1.le⟩)
  refine ⟨I_prime_deviation_indexed u b s Prod.fst hfst (fun a ha => (hs a ha).1), ?_⟩
  apply (I_prime_deviation_indexed u (2*b) s Prod.snd hsnd (fun a ha => (hs a ha).2.1)).trans
  rw [Nat.cast_mul, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by positivity)

/-- Disjoint comparable prime pairs of any prescribed reciprocal mass with both
absolute error bounds on the ordinary law. -/
theorem exists_prime_pairs_deviation (B : ℕ) (K : ℝ) :
    ∃ s : Finset (ℕ × ℕ),
      (∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1) ∧
      (∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2}) ∧
      K ≤ (∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u b (fun _ n => |(∑ a ∈ s, if a.1 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.1 : ℝ)⁻¹)|) ≤ (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) ∧
      I u (2*b) (fun _ n => |(∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0) -
        (∑ a ∈ s, (a.2 : ℝ)⁻¹)|) ≤ 2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) := by
  obtain ⟨s, hs, hd, hK⟩ := exists_prime_pairs B K
  exact ⟨s, hs, hd, hK, pair_deviation_le u b s hs hd⟩

end Chowla.Swap
