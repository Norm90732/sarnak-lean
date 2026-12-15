module

public import Chowla.Sieve.Model
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Finite Euler-product lower bounds

Remove multiples of one prime at a time from the harmonic sum.
Division by that prime injects the removed integers into the preceding
sifted set, with an exact change of their reciprocal weights.
No infinite product or asymptotic prime distribution is involved. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def survivors (n : ℕ) (T : Finset ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun a => ∀ p ∈ T, ¬ p ∣ a

lemma mem_survivors {n a : ℕ} {T : Finset ℕ} :
    a ∈ survivors n T ↔ (1 ≤ a ∧ a ≤ n) ∧ ∀ p ∈ T, ¬ p ∣ a := by
  simp [survivors]

lemma removed_sum (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (∑ a ∈ survivors n T with p ∣ a, (a : ℝ)⁻¹) ≤
      (p : ℝ)⁻¹ * ∑ a ∈ survivors n T, (a : ℝ)⁻¹ := by
  let M := (survivors n T).filter fun a => p ∣ a
  have he (a : ℕ) (ha : a ∈ M) : p * (a / p) = a :=
    Nat.mul_div_cancel' (mem_filter.mp ha).2
  have hin : Set.InjOn (fun a => a / p) M := by
    intro a ha b hb hab
    exact (he a ha).symm.trans ((congrArg (p * ·) hab).trans (he b hb))
  have hsub : M.image (fun a => a / p) ⊆ survivors n T := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    obtain ⟨ha1, ha2⟩ := mem_survivors.mp (mem_filter.mp ha).1
    refine mem_survivors.mpr ⟨⟨?_, (Nat.div_le_self _ _).trans ha1.2⟩, ?_⟩
    · by_contra! h
      have hz : a / p = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp h)
      have := he a ha
      rw [hz, mul_zero] at this
      omega
    · intro q hq hd
      apply ha2 q hq
      exact (he a ha) ▸ dvd_mul_of_dvd_right hd p
  calc
    _ = (p : ℝ)⁻¹ * ∑ b ∈ M.image (fun a => a / p), (b : ℝ)⁻¹ := by
      rw [sum_image hin, mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [← mul_inv, ← Nat.cast_mul, he a ha]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) (by positivity)

def siftMass (n : ℕ) (T : Finset ℕ) : ℝ := ∑ a ∈ survivors n T, (a : ℝ)⁻¹

lemma sift_insert (n p : ℕ) (hp : 0 < p) (T : Finset ℕ) :
    (1 - (p : ℝ)⁻¹) * siftMass n T ≤ siftMass n (insert p T) := by
  have h : survivors n (insert p T) = (survivors n T).filter (fun a => ¬ p ∣ a) := by
    ext a
    simp only [mem_survivors, mem_filter, forall_mem_insert]
    tauto
  have hsplit := sum_filter_add_sum_filter_not (survivors n T) (fun a => p ∣ a)
    (fun a => (a : ℝ)⁻¹)
  have hrem := removed_sum n p hp T
  unfold siftMass
  rw [h]
  linarith

lemma sift_density (n : ℕ) (T : Finset ℕ) (hp : ∀ p ∈ T, 2 ≤ p) :
    density id T * (harmonic n : ℝ) ≤ siftMass n T := by
  induction T using Finset.induction_on with
  | empty =>
    simp [density, siftMass, survivors, harmonic_eq_sum_Icc]
  | @insert p T hpt ih =>
    have h := hp p (mem_insert_self _ _)
    have h1 : (p : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ p by omega))
    unfold density
    rw [prod_insert hpt, id_eq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun q hq => hp q (mem_insert_of_mem hq))
      (sub_nonneg.mpr h1)).trans (sift_insert n p (by omega) T)

theorem euler_lower (n : ℕ) (hn : 0 < n) :
    Real.log n ≤ (density id (Nat.primesLE n))⁻¹ := by
  have h2 : ∀ p ∈ Nat.primesLE n, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).two_le
  have hd : 0 < density id (Nat.primesLE n) :=
    prod_pos fun p hp => sub_pos.mpr (inv_lt_one_of_one_lt₀
      (by exact_mod_cast show 1 < id p from h2 p hp))
  have h : survivors n (Nat.primesLE n) = {1} := by
    ext a
    rw [mem_survivors, mem_singleton]
    constructor
    · rintro ⟨⟨ha, ha'⟩, h⟩
      by_contra hne
      obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
      exact h p (Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd ha hd).trans ha', hp⟩) hd
    · rintro rfl
      refine ⟨⟨le_rfl, hn⟩, fun p hp hdiv => ?_⟩
      exact (Nat.prime_of_mem_primesLE hp).ne_one (Nat.eq_one_of_dvd_one hdiv)
  have hmass := sift_density n (Nat.primesLE n) h2
  rw [siftMass, h, sum_singleton, Nat.cast_one, inv_one] at hmass
  have hh : Real.log n ≤ (harmonic n : ℝ) := by
    refine (Real.log_le_log (Nat.cast_pos.mpr hn) ?_).trans (log_add_one_le_harmonic n)
    exact_mod_cast Nat.le_succ n
  rw [← one_div, le_div_iff₀ hd, mul_comm]
  exact (mul_le_mul_of_nonneg_left hh hd.le).trans hmass

end Chowla.Sieve
