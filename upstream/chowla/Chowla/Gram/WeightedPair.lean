module

public import Chowla.Gram.WeightedProduct
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # The old mark as a density in the harmonic pairing -/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h q : ℕ} {P Q : Finset ℕ} {X R ρ : ℝ} {W : Waves}
  {a b : Word}

lemma periodic_harmonic {g : ℕ → ℝ} (hq : 0 < q) (hx : (q:ℝ) ≤ X)
    (hg : Periodic g q) (hn : ∀ z, 0 ≤ g z) :
    (∑ n ∈ window X, harmonicWeight n * g n) ≤ 512 * periodMean q g := by
  have hh : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hX : 0 < X := by linarith
  have hsub : window X ⊆ range (⌈X*16⌉₊+1) := by
    intro n h
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Iic.mp (mem_filter.mp h).1))
  have hbound (n : ℕ) (h : n ∈ window X) : harmonicWeight n ≤ 16 / X := by
    have hn' := (window_bound hX).positive n h
    rw [harmonicWeight, ← one_div, div_le_div_iff₀ (by positivity) hX]
    linarith only [(mem_window.mp h).1]
  have hlen : (↑(⌈X*16⌉₊+1):ℝ)+q ≤ 32*X := by
    rw [Nat.cast_add,Nat.cast_one]
    linarith [Nat.ceil_lt_add_one (show 0 ≤ X*16 by positivity)]
  calc
    _ ≤ ∑ n ∈ window X, 16 / X * g n :=
      sum_le_sum fun n h => mul_le_mul_of_nonneg_right (hbound n h) (hn n)
    _ ≤ ∑ n ∈ range (⌈X*16⌉₊+1), 16 / X * g n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => mul_nonneg (by positivity) (hn n))
    _ ≤ 16 / X * (32*X * periodMean q g) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((range_bound hq hg hn _).trans (mul_le_mul_of_nonneg_right hlen (pm_nonneg hn)))
        (by positivity)
    _ = _ := by field_simp; ring

def weightedMeasure (H n : ℕ) : ℝ := harmonicWeight n * markMean H 0 n

lemma weighted_nonneg (H n : ℕ) : 0 ≤ weightedMeasure H n :=
  mul_nonneg (harmonic_nonneg _) (markMean_nonneg H 0 n)

def signs : Word := fun n => (L n : ℂ)

/-- The paired vector has uniformly bounded norm even for a very
small reciprocal mass of the old band. -/
lemma signs_energy (hX : 0 < X) (hH : (primes H).Nonempty) :
    ∑ n ∈ window X, weightedMeasure H n * ‖signs n‖^2 ≤ 100 := by
  apply le_trans _ (le_trans (old_harmonic (window_bound hX) hH) (by norm_num))
  refine sum_le_sum fun n _ => ?_
  have hu : ‖signs n‖ ≤ 1 := by
    rw [signs,Complex.norm_real,Real.norm_eq_abs]
    exact Law.abs_L n
  apply (mul_le_of_le_one_right (weighted_nonneg H n)
    (pow_le_one₀ (norm_nonneg _) hu)).trans
  rw [weightedMeasure,harmonicWeight,← div_eq_inv_mul]

lemma weighted_pair (H : ℕ) (X : ℝ) (a : Word) :
    pair (window X) (weightedMeasure H) signs a =
      pair (window X) harmonicWeight (Wave.weighted H) a := by
  refine sum_congr rfl fun n _ => ?_
  simp only [signs, Wave.weighted, weightedMeasure,Complex.ofReal_mul]
  ring

lemma weighted_pair_two (H : ℕ) (P Q : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b) =
      ip (fun n => ((gap P n * oldGap H Q n : ℝ):ℂ)) (product a b) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [product,on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,weightedMeasure,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply,product,oldGap]
  ring

lemma weighted_diagonal {w : ℝ} (hh : 0 < h) (hH : (primes H).Nonempty)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (hd : Disjoint P (primes H))
    (hl : ((modulus P * oldPeriod H:ℕ):ℝ) ≤ X) (hw : w ≤ mass P)
    (ha : W.Aligned h 1 a) :
    w * ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap P a)‖ ≤ 768 := by
  have hm := mass_pos hp hs
  let g (z : ℕ) := gap P z ^ 2 * markMean H 0 z
  have hper : Periodic g (modulus P * oldPeriod H) := by
    have h₁ : Periodic (gap P) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic P).nsmul (oldPeriod H)
    have h₂ : Periodic (markMean H 0) (modulus P * oldPeriod H) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus P)
    intro z
    simp only [g,h₁ z,h₂ z]
  have hsum := periodic_harmonic (Nat.mul_pos (modulus_pos hp) (old_pos H)) hl hper
    (fun z => mul_nonneg (sq_nonneg _) (markMean_nonneg H 0 z))
  apply le_trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
  rw [norm_pair_self (fun n _ => weighted_nonneg H n)]
  have hh' (n : ℕ) : weightedMeasure H n * ‖timesGap P a n‖^2 ≤ harmonicWeight n * g n := by
    rw [timesGap,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
      (weighted_nonneg H n)).trans
    unfold weightedMeasure g
    exact le_of_eq (by ring)
  calc
    _ ≤ mass P * (512 * periodMean (modulus P * oldPeriod H) g) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum (fun n _ => hh' n)).trans hsum) hm.le
    _ ≤ mass P * (512 * (1 / mass P)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (oldGap_diagonal hp hs hH hd) (by norm_num)) hm.le
    _ = 512 := by field_simp
    _ ≤ 768 := by norm_num

/-- Off-diagonal cost with a free approximation mesh. -/
def weightedPrice (R ρ : ℝ) : ℝ := 3072 * (8/R + 8*ρ)

lemma weighted_off (hn : LooseNet W (3*h) R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*h:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H))
    (hqX : ((modulus P * (modulus Q * oldPeriod H):ℕ):ℝ) ≤ X/32) (hX : 64*(h:ℝ) ≤ X)
    (h₁ : InWindow X 4 a) (ha : W.Aligned h 1 a) (hb : W.Aligned h 1 b) :
    ‖pair (window X) (weightedMeasure H) (timesGap P a) (timesGap Q b)‖ ≤
      weightedPrice R ρ := by
  rw [weighted_pair_two _ _ _ h₁]
  exact (weighted_envelope hn (by positivity) hr hp hs hm hl hq hs' hm' hd hH hd₁ hd₂).aligned
    hh (Nat.mul_pos (modulus_pos hp) (Nat.mul_pos (modulus_pos hq) (old_pos H))) hqX hX
    (product_window h₁ b) (product_aligned ha hb)

end Chowla.Gram
