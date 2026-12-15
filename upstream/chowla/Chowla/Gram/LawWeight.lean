module

public import Chowla.Gram.Four
public import Chowla.Waves.Prefix
public import Chowla.Ladder.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The external mark in the ordinary-law problem

It uses an unweighted average of prime kernels, not the reciprocal-mass
normalization used in the auxiliary bands. Its first moment is exactly
one, and its diagonal variance costs at most twice the lower endpoint
divided by the number of primes.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped BigOperators ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg mem_primes)

variable {H p q : ℕ}

def oldPeriod (H : ℕ) := modulus (primes H)

def oldBound (H : ℕ) : ℝ := 1 + 2*(H:ℝ)/(primes H).card

lemma old_prime (H p : ℕ) (hp : p ∈ primes H) : p.Prime := (mem_primes.mp hp).2

lemma old_pos (H : ℕ) : 0 < oldPeriod H := modulus_pos (old_prime H)

lemma old_periodic (H : ℕ) : Periodic (markMean H 0) (oldPeriod H) := by
  intro z
  simp only [markMean,expect_eq_sum_div_card]
  congr 1
  exact sum_congr rfl fun p h => by simp [Erase.mark, oldPeriod, ← Nat.dvd_add_iff_left (dvd_modulus h)]

lemma mark_as_hit (p z : ℕ) : Erase.mark p z = p * hit p z := by
  simp only [Erase.mark,hit]
  split <;> simp

lemma pm_kernel (hp : 0 < p) : periodMean p (Erase.mark p) = 1 := by
  have he : Erase.mark p = fun z => p * hit p z := funext (mark_as_hit p)
  rw [he,pm_mul,pm_hit hp,mul_one_div,div_self (by positivity)]

lemma kernel_periodic (p : ℕ) : Periodic (Erase.mark p) p := by
  intro n
  simp [Erase.mark]

lemma old_mean (hs : (primes H).Nonempty) : periodMean (oldPeriod H) (markMean H 0) = 1 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have hh (p : ℕ) (h : p ∈ primes H) : periodMean (oldPeriod H) (Erase.mark p) = 1 :=
    (pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p)).trans
      (pm_kernel (old_prime H p h).pos)
  have he : markMean H 0 = fun z => (∑ p ∈ primes H, Erase.mark p z) *
      ((primes H).card:ℝ)⁻¹ := by
    funext z
    simp only [markMean,expect_eq_sum_div_card,div_eq_mul_inv]
  rw [he,pm_mul',pm_sum _ _ Erase.mark, sum_congr rfl hh, sum_const, nsmul_eq_mul,
    mul_one, mul_inv_cancel₀ (by positivity)]

private lemma old_pair (h : p ∈ primes H) (k : q ∈ primes H) :
    periodMean (oldPeriod H) (fun z => Erase.mark p z * Erase.mark q z) ≤
      1 + (if p = q then 2*(H:ℝ) else 0) := by
  have hp := old_prime H p h
  have hq := old_prime H q k
  by_cases he : p = q
  · subst q
    have heq : (fun z => Erase.mark p z * Erase.mark p z) =
        fun z => (p:ℝ) * Erase.mark p z := by
      funext z
      simp only [Erase.mark]
      split <;> simp
    rw [heq,pm_mul,pm_multiple (old_pos H) (dvd_modulus h) (kernel_periodic p),
      pm_kernel hp.pos,ite_eq_left rfl]
    have he : (p:ℝ) < 2*H := by exact_mod_cast (mem_primes.mp h).1.2
    linarith
  · have hc := (Nat.coprime_primes hp hq).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => Erase.mark p z * Erase.mark q z) (p*q) := by
      intro z
      simp only [Erase.mark, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    rw [pm_multiple (old_pos H) hd hh, pm_independent hp.pos hq.pos hc
      (kernel_periodic p) (kernel_periodic q), pm_kernel hp.pos, pm_kernel hq.pos,
      ite_eq_right he,add_zero,one_mul]

lemma old_second (hs : (primes H).Nonempty) :
    periodMean (oldPeriod H) (fun z => markMean H 0 z ^ 2) ≤ oldBound H := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have he (z : ℕ) : markMean H 0 z ^ 2 =
      (∑ p ∈ primes H, ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z) *
        (((primes H).card:ℝ)⁻¹)^2 := by
    rw [markMean,expect_eq_sum_div_card, div_eq_mul_inv, mul_pow,sq (∑ _ ∈ _, _),sum_mul_sum]
  simp_rw [he]
  rw [pm_mul',pm_sum _ _ (fun p z => ∑ q ∈ primes H, Erase.mark p z * Erase.mark q z)]
  calc
    _ ≤ (∑ p ∈ primes H, ∑ q ∈ primes H, ((1:ℝ) +
        (if p = q then 2*(H:ℝ) else 0))) * (((primes H).card:ℝ)⁻¹)^2 := by
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum _ _ (fun q z => Erase.mark p z * Erase.mark q z)]
      exact sum_le_sum fun q k => old_pair h k
    _ = (((primes H).card:ℝ)^2 + (primes H).card * (2*(H:ℝ))) *
        (((primes H).card:ℝ)⁻¹)^2 := by
      simp only [sum_add_distrib]
      congr 2
      · simp [sq]
      · rw [← nsmul_eq_mul, ← sum_const]
        exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by unfold oldBound; field_simp

lemma old_harmonic {S : Finset ℕ} (hw : Window S 256) (hs : (primes H).Nonempty) :
    ∑ n ∈ S, markMean H 0 n / (n:ℝ) ≤ 9 := by
  have hc : 0 < (primes H).card := card_pos.mpr hs
  have h (p : ℕ) (hp : p ∈ primes H) :
      ∑ n ∈ S, Erase.mark p n / (n:ℝ) ≤ 9 := by
    have hpp := (old_prime H p hp).pos
    have hh := Ladder.window_multiples (j := 8) hw hpp
    have he : (∑ n ∈ S, Erase.mark p n / (n:ℝ)) =
        (p:ℝ) * ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
      rw [mul_sum]
      exact sum_congr rfl fun n _ => by rw [mark_as_hit,hit,mul_div_assoc]
    rw [he]
    refine (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_cancel₀ _ (by positivity)]
    norm_num
  have he (n : ℕ) : markMean H 0 n / (n:ℝ) =
      (∑ p ∈ primes H, Erase.mark p n / (n:ℝ)) / (primes H).card := by
    rw [markMean,expect_eq_sum_div_card,div_right_comm,sum_div]
  simp_rw [he]
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity)]
  exact (sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])

end Chowla.Gram
