module

public import Chowla.Sieve.Fejer
public import Chowla.Sieve.Distribution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Sharpening a coarse denominator to the original tolerance

Sort the visits according to their nearest lifted integer. One fiber
has a large diameter by interval distribution. On that fiber the
difference between two lifted phase values is at most twice the
tolerance, without an integer error. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {P U D B j : ℕ} {η α : ℝ} {W : ℕ → ℝ}

lemma Near.round_bound {x : ℝ} (h : Near η x) : |x - round x| ≤ η := by
  obtain ⟨a, ha⟩ := h
  exact (round_le x a).trans ha

lemma Near.rescale (h : Near η (α*(P:ℝ)^j))
    {b : ℕ} (hb : b ≤ B) (a : ℤ) :
    Near (B*η) (((b:ℝ)*α-a)*(P:ℝ)^j) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨b*m-a*(P:ℤ)^j, ?_⟩
  push_cast
  rw [show ((b:ℝ)*α-a)*(P:ℝ)^j - (b*(m:ℝ)-a*(P:ℝ)^j) =
      b * (α*(P:ℝ)^j-m) by ring, abs_mul, Nat.abs_cast]
  exact mul_le_mul (Nat.cast_le.mpr hb) hm (abs_nonneg _) (Nat.cast_nonneg _)

private lemma heavy_fiber {S : Finset ℕ} (T : Finset ℤ) (ht : T.Nonempty)
    (f : ℕ → ℤ) (hf : ∀ n ∈ S, f n ∈ T) (W : ℕ → ℝ) :
    ∃ r ∈ T, (∑ n ∈ S, W n) ≤ T.card * ∑ n ∈ S with f n = r, W n := by
  let g (r : ℤ) := ∑ n ∈ S with f n = r, W n
  obtain ⟨r, hr, hmax⟩ := exists_max_image T g ht
  refine ⟨r, hr, ?_⟩
  rw [← sum_fiberwise_of_maps_to hf]
  exact (sum_le_sum hmax).trans_eq (by rw [sum_const, nsmul_eq_mul])

private lemma power_gap {p q L : ℕ} (hj : 0 < j) (hp : P ≤ p) (hq : p ≤ q)
    (hgap : P ≤ L*(q-p)) : (P:ℝ)^j ≤ (L:ℝ)*((q:ℝ)^j - (p:ℝ)^j) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hq' : (p:ℝ) ≤ q := Nat.cast_le.mpr hq
  have hp' : (P:ℝ) ≤ p := Nat.cast_le.mpr hp
  have hh := (Nat.cast_le.mpr hgap : (P:ℝ) ≤ (↑(L*(q-p)) : ℝ))
  rw [Nat.cast_mul, Nat.cast_sub hq] at hh
  calc
    _ = (P:ℝ)^k * P := pow_succ _ _
    _ ≤ (P:ℝ)^k * (L*(q-(p:ℝ))) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = L * ((P:ℝ)^k * (q-(p:ℝ))) := by ring
    _ ≤ L * ((p:ℝ)^k * (q-(p:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hp' _) (sub_nonneg.mpr hq')) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [pow_succ, pow_succ]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_sub]
      exact sub_le_sub (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hq' _) (Nat.cast_nonneg _)) le_rfl

/-- Number of possible nearest integers when the scaled leading
coefficient has magnitude at most B. -/
def slots (j B : ℕ) := 2 * (2^j*B + 1) + 1

theorem Accurate.sharpen (h : Accurate j P U W) (hp : 0 < P) (hj : 0 < j)
    (hU : 4*(D * slots j B) ≤ U) (hP : 4*(D * slots j B) ≤ P)
    (S : Finset ℕ) (hs : S ⊆ primes P) (hm : (P:ℝ) ≤ D * ∑ n ∈ S, W n)
    (hη : η ≤ 1) (hnear : ∀ n ∈ S, Near η (α*(n:ℝ)^j))
    (hcoarse : |α| * (P:ℝ)^j ≤ B) :
    |α| * (P:ℝ)^j ≤ 8 * (D * (slots j B : ℝ)) * η := by
  let r := 2^j * B + 1
  let T := Icc (-(r:ℤ)) (r:ℤ)
  let f (n : ℕ) := round (α*(n:ℝ)^j)
  have ht : T.Nonempty := ⟨0, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hc : T.card = slots j B := by
    unfold T slots r
    rw [Int.card_Icc]
    omega
  have hf (n : ℕ) (hn : n ∈ S) : f n ∈ T := by
    have hn' : (n:ℝ) ≤ 2*P := by exact_mod_cast (mem_primes.mp (hs hn)).1.2.le
    have hb : |α*(n:ℝ)^j| ≤ (2:ℝ)^j * B := by
      rw [abs_mul, abs_pow, Nat.abs_cast]
      apply (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' j) (abs_nonneg α)).trans
      rw [mul_pow, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hcoarse (by positivity)
    have hn0 : |α*(n:ℝ)^j - f n| ≤ 1 := (hnear n hn).round_bound.trans hη
    have hreal : |(f n:ℝ)| ≤ (r:ℝ) := by
      unfold r
      push_cast
      rw [abs_le] at hn0 hb ⊢
      constructor <;> linarith
    have hint : |f n| ≤ (r:ℤ) := by exact_mod_cast hreal
    exact mem_Icc.mpr (abs_le.mp hint)
  obtain ⟨a, _, ha⟩ := heavy_fiber T ht f hf W
  rw [hc] at ha
  let V := S.filter fun n => f n = a
  have hvm : (P:ℝ) ≤ (↑(D * slots j B):ℝ) * ∑ n ∈ V, W n := by
    rw [Nat.cast_mul, mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg D))
  have hvs : V ⊆ range (2*P) := fun n hn => mem_range.mpr
    (mem_primes.mp (hs (mem_filter.mp hn).1)).1.2
  obtain ⟨p, hpv, q, hqv, hpq, hgap⟩ := h.separated hp hU hP V hvs hvm
  have hclose (n : ℕ) (hn : n ∈ V) : |α*(n:ℝ)^j - a| ≤ η := by
    rw [← (mem_filter.mp hn).2]
    exact (hnear n (mem_filter.mp hn).1).round_bound
  have hd : |α| * ((q:ℝ)^j - (p:ℝ)^j) ≤ 2*η := by
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) p) (Nat.cast_le.mpr hpq) j
    rw [← abs_of_nonneg (sub_nonneg.mpr hpow), ← abs_mul, mul_sub, abs_le]
    have h1 := abs_le.mp (hclose p hpv)
    have h2 := abs_le.mp (hclose q hqv)
    constructor <;> linarith
  have hpow := power_gap hj (mem_primes.mp (hs (mem_filter.mp hpv).1)).1.1 hpq hgap
  refine (mul_le_mul_of_nonneg_left hpow (abs_nonneg α)).trans ?_
  rw [mul_left_comm, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring)

end Chowla.Sieve
