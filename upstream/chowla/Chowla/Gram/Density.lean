module

public import Chowla.Gram.PrimeSupply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # From a short-interval prime count to densities and reciprocal masses -/

@[expose] public section
noncomputable section
open Finset
open Real (log)

namespace Chowla.Gram
open Levels Levels.Band
open Law (primes mem_primes)

structure Dense (P : Finset ℕ) (x : ℕ) (ξ : ℝ) : Prop where
  base : 2 ≤ x
  pos : 0 < ξ
  subset : P ⊆ primes x
  count : (x:ℝ)*ξ ≤ 64*(P.card:ℝ)*log x

namespace Dense

variable {P : Finset ℕ} {x k H : ℕ} {ξ R : ℝ} (hp : Dense P x ξ)
include hp

lemma x_pos : 0 < x := lt_of_lt_of_le (by decide) hp.base

lemma log_pos : 0 < log (x:ℝ) :=
  Real.log_pos (by exact_mod_cast hp.base)

lemma prime (p : ℕ) (h : p ∈ P) : p.Prime := old_prime x p (hp.subset h)

lemma nonempty : P.Nonempty := by
  have hx := hp.x_pos
  have he := hp.pos
  have hc := hp.count
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero,zero_mul] at hc
  exact (not_lt_of_ge hc) (by positivity)

lemma positive : 0 < mass P := mass_pos hp.prime hp.nonempty

lemma small : mass P ≤ 1 := by
  have hx := hp.x_pos
  have hc : P.card ≤ x := by
    apply le_trans (card_le_card (hp.subset.trans (filter_subset _ _)))
    rw [Nat.card_Ico]
    omega
  calc
    _ ≤ ∑ _p ∈ P, 1/(x:ℝ) := sum_le_sum fun p h =>
      one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1)
    _ = (P.card:ℝ) / x := by rw [sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ 1 := (div_le_one (by positivity)).mpr (Nat.cast_le.mpr hc)

lemma count_le_mass : (P.card:ℝ) ≤ 2*x*mass P := by
  rw [mass,mul_sum]
  calc
    _ = ∑ _p ∈ P, (1:ℝ) := by simp
    _ ≤ _ := by
      refine sum_le_sum fun p h => ?_
      have hh := (hp.prime p h).pos
      rw [mul_one_div,le_div_iff₀ (by positivity),one_mul]
      exact_mod_cast (mem_primes.mp (hp.subset h)).1.2.le

lemma mass_lower : ξ ≤ 128*mass P*log x := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hp.x_pos : 0 < (x:ℝ))
  linarith only [hp.count,mul_le_mul_of_nonneg_right hp.count_le_mass hp.log_pos.le]

lemma reciprocal (hx : x ≤ H) (hR : 128 * oldBound H * log H ≤ R * ξ) :
    oldBound H / mass P ≤ R := by
  have hu : ξ ≤ 128*mass P*log H := hp.mass_lower.trans
    (mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr hp.x_pos)
      (Nat.cast_le.mpr hx)) (by have := hp.positive; positivity))
  have h : 0 ≤ oldBound H := by unfold oldBound; positivity
  rw [div_le_iff₀ hp.positive]
  apply le_of_mul_le_mul_right _ hp.pos
  linarith only [mul_le_mul_of_nonneg_left hu h,
    mul_le_mul_of_nonneg_left hR hp.positive.le]

lemma lower_weight (hk : 0 < k) (hl : log x ≤ 2*(k:ℝ)) :
    ξ / (256*k) ≤ mass P := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [hp.mass_lower,mul_le_mul_of_nonneg_left hl hp.positive.le]

lemma density : ((primes x).card:ℝ) ≤ (256/ξ)*P.card := by
  have h := hp.pos
  rw [div_mul_eq_mul_div,le_div_iff₀ h]
  apply le_of_mul_le_mul_right _ hp.log_pos
  linarith only [hp.count,mul_le_mul_of_nonneg_right (dyadic_upper hp.x_pos) h.le]

lemma density' : ((primes x).card:ℝ) ≤ (512/ξ)*P.card := by
  have h := hp.pos
  exact hp.density.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by norm_num) h.le) (Nat.cast_nonneg _))

lemma cap (p : ℕ) (h : p ∈ P) : weight P p * (primes x).card ≤ 512/ξ := by
  have hh := (hp.prime p h).pos
  have hd := hp.positive
  have hv : (x:ℝ) ≤ p := Nat.cast_le.mpr (mem_primes.mp (hp.subset h)).1.1
  have hc : (P.card:ℝ) ≤ 2*((p:ℝ)*mass P) := by
    linarith only [hp.count_le_mass,mul_le_mul_of_nonneg_right hv hd.le]
  have he := hp.pos
  rw [weight, one_div, inv_mul_le_iff₀ (by positivity)]
  linarith only [hp.density,mul_le_mul_of_nonneg_left hc
    (show 0 ≤ 256/ξ by positivity),show 512/ξ = 2*(256/ξ) by ring,
    show ((p:ℝ)*mass P)*(512/ξ) = (256/ξ)*(2*((p:ℝ)*mass P)) by ring]

end Dense
end Chowla.Gram
