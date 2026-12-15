module

public import Chowla.Gram.Period
public import Chowla.Gram.Harmonic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Complete-period mean and variance of a prime-divisor mark -/

@[expose] public section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos dvd_modulus)
open Levels.Band

variable {p q : ℕ} {P : Finset ℕ}

/-- An unnormalized indicator for use in the reciprocal-mass convention. -/
def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0

lemma hit_nonneg (p n : ℕ) : 0 ≤ hit p n := by unfold hit; split <;> norm_num

lemma hit_periodic (p : ℕ) : Periodic (hit p) p := by
  intro n
  simp [hit]

lemma pm_hit (hp : 0 < p) : periodMean p (hit p) = 1 / (p:ℝ) := by
  rw [periodMean,sum_eq_single_of_mem 0 (mem_range.mpr hp)]
  · simp [hit]
  · intro n hn hne
    exact ite_eq_right (fun h => (mem_range.mp hn).not_ge (Nat.le_of_dvd
      (Nat.pos_of_ne_zero hne) h))

private lemma pm_hit_mul (hp : ∀ p ∈ P, Nat.Prime p) (h : p ∈ P) (k : q ∈ P) :
    periodMean (modulus P) (fun z => hit p z * hit q z) ≤
      (1 / (p:ℝ)) * (1 / (q:ℝ)) + (if p = q then 1 / (p:ℝ) else 0) := by
  have hpos := (hp p h).pos
  by_cases he : p = q
  · subst q
    have heq : (fun z => hit p z * hit p z) = hit p := by
      funext z
      simp only [hit]
      split <;> simp
    rw [heq,pm_multiple (modulus_pos hp) (dvd_modulus h) (hit_periodic p),pm_hit hpos,
      ite_eq_left rfl]
    exact le_add_of_nonneg_left (by positivity)
  · have hc := (Nat.coprime_primes (hp p h) (hp q k)).mpr he
    have hd := hc.mul_dvd_of_dvd_of_dvd (dvd_modulus h) (dvd_modulus k)
    have hh : Periodic (fun z => hit p z * hit q z) (p*q) := by
      intro z
      simp only [hit, ← Nat.dvd_add_iff_left (dvd_mul_right p q),
        ← Nat.dvd_add_iff_left (dvd_mul_left q p)]
    have hq := (hp q k).pos
    rw [pm_multiple (modulus_pos hp) hd hh, pm_independent hpos hq hc
      (hit_periodic p) (hit_periodic q), pm_hit hpos, pm_hit hq, ite_eq_right he, add_zero]

lemma mark_periodic (P : Finset ℕ) : Periodic (mark P) (modulus P) := by
  intro z
  simp only [mark]
  congr 1
  exact sum_congr rfl fun p hp => by simp [← Nat.dvd_add_iff_left (dvd_modulus hp)]

lemma gap_periodic (P : Finset ℕ) : Periodic (gap P) (modulus P) := by
  intro z
  simp only [gap,mark_periodic P z]

lemma pm_mark (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (mark P) = 1 := by
  change periodMean (modulus P) (fun z => (mass P)⁻¹ * ∑ p ∈ P, hit p z) = _
  rw [pm_mul,pm_sum]
  have hh : (∑ p ∈ P, periodMean (modulus P) (hit p)) = mass P :=
    sum_congr rfl fun p h => (pm_multiple (modulus_pos hp) (dvd_modulus h)
      (hit_periodic p)).trans (pm_hit (hp p h).pos)
  rw [hh,inv_mul_cancel₀ (mass_pos hp hs).ne']

lemma pm_mark_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => mark P z ^ 2) ≤ 1 + 1 / mass P := by
  have hm := mass_pos hp hs
  have hx (z : ℕ) : mark P z ^ 2 =
      (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, hit p z * hit q z := by
    change ((mass P)⁻¹ * ∑ p ∈ P, hit p z) ^ 2 = _
    rw [mul_pow,sq (∑ p ∈ P, _), sum_mul_sum]
  simp_rw [hx]
  rw [pm_mul, pm_sum (modulus P) P (fun p z => ∑ q ∈ P, hit p z * hit q z)]
  calc
    _ ≤ (mass P)⁻¹ ^ 2 * ∑ p ∈ P, ∑ q ∈ P, ((1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then 1 / (p:ℝ) else 0)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun p h => ?_) (sq_nonneg _)
      rw [pm_sum (modulus P) P (fun q z => hit p z * hit q z)]
      exact sum_le_sum fun q k => pm_hit_mul hp h k
    _ = (mass P)⁻¹ ^ 2 * (mass P * mass P + mass P) := by
      simp only [mass, sum_add_distrib, sum_mul_sum]
      congr 2
      exact sum_congr rfl fun p h => by simp [h]
    _ = _ := by field_simp

lemma pm_gap_abs (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => |gap P z|) ≤ 2 := by
  have h (z : ℕ) : |gap P z| ≤ mark P z + 1 := by
    rw [gap]
    simpa only [abs_of_nonneg (mark_nonneg P z),abs_one] using abs_sub (mark P z) 1
  refine (pm_mono h).trans ?_
  rw [pm_add _ (mark P) (fun _ => 1), pm_mark hp hs, pm_const (modulus_pos hp)]
  norm_num

lemma pm_gap_sq (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) :
    periodMean (modulus P) (fun z => gap P z ^ 2) ≤ 1 / mass P := by
  have he (z : ℕ) : gap P z ^ 2 = mark P z^2 + ((-2)*mark P z + 1) := by
    unfold gap
    ring
  simp_rw [he]
  rw [pm_add, pm_add, pm_mul, pm_const (modulus_pos hp), pm_mark hp hs]
  linarith only [pm_mark_sq hp hs]

end Chowla.Gram
