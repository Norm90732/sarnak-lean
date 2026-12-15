module

public import Chowla.Sieve.BandError
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Quantitative cost of the CRT comparison

A truncation of degree 2r at a band ending at 2^(2L) costs
at most 2^(10 L r), including the modulus factor. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_cost (hR : 0 < R) (i : Fin k) :
    cost Subtype.val (bands R k i) (depth R k i) ≤
      (2 : ℝ) ^ (10 * (R * 2^i.val) * depth R k i) := by
  let L := R * 2^i.val
  let x := (2 : ℝ) ^ (2 * L)
  have hL : 1 ≤ L := show 0 < L by unfold L; positivity
  have he : (edge R (i.val+1) : ℝ) = x := by rw [edge_succ]; push_cast; rfl
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hcard : ((bands R k i).card : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast card_band_le _ _ _
  have hp (p) (hp : p ∈ bands R k i) : (p.val : ℝ) ≤ x := by
    rw [← he]
    exact_mod_cast ((mem_band p).mp hp).2
  have hb : 1 + (bands R k i).card * x ≤ (2 : ℝ) ^ (5 * L) := by
    calc
      _ ≤ x*x + x*x := add_le_add (one_le_mul_of_one_le_of_one_le hx hx)
        (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans hx))
      _ = (2 : ℝ) ^ (2*L + 2*L + 1) := by
        unfold x
        rw [pow_succ, pow_add]
        ring
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  calc
    _ ≤ (1 + (bands R k i).card * x) ^ (2 * depth R k i) :=
      cost_le (zero_le_one.trans hx) hp _
    _ ≤ ((2 : ℝ)^(5*L)) ^ (2 * depth R k i) :=
      pow_le_pow_left₀ (by unfold x; positivity) hb _
    _ = _ := by rw [← pow_mul]; congr 1; unfold L; ring

lemma bands_cost_normalized (hR : 0 < R) (i : Fin k) (t : ℕ) :
    (density Subtype.val (bands R k i) ^ t)⁻¹ *
        cost Subtype.val (bands R k i) (depth R k i) ^ t ≤
      (2 : ℝ) ^ ((16 + 10 * (R * 2^i.val) * depth R k i) * t) := by
  rw [← inv_pow, ← mul_pow, pow_mul, pow_add]
  have hD := density_pos (fun p => (index_prime p).two_le) (bands R k i)
  have hc := cost_nonneg Subtype.val (bands R k i) (depth R k i)
  exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr hD).le hc)
    (mul_le_mul (bands_inv_density hR i) (bands_cost hR i) hc (by positivity)) t

lemma geom_two (k : ℕ) : ∑ i ∈ range k, 2^i ≤ (2:ℕ)^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

lemma weighted_depth_range (R k : ℕ) :
    (∑ i ∈ range k, 2^i * (R + (k - 1 - i))) ≤ 2^k * (R+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he (i : ℕ) (hi : i ∈ range k) :
        2^i * (R + (k + 1 - 1 - i)) = 2^i * (R + (k - 1 - i)) + 2^i := by
      rw [← Nat.mul_succ]
      congr 1
      have := mem_range.mp hi
      omega
    rw [sum_range_succ, sum_congr rfl he, sum_add_distrib]
    calc
      _ ≤ 2^k * (R+1) + 2^k + 2^k * (R + (k+1-1-k)) :=
        Nat.add_le_add_right (add_le_add ih (geom_two k)) _
      _ = _ := by simp only [Nat.add_sub_cancel, Nat.sub_self, add_zero, pow_succ]; ring

lemma total_depth (hR : 0 < R) (k : ℕ) :
    (∑ i : Fin k, (16 + 10 * (R * 2^i.val) * depth R k i)) ≤
      (R * 2^k) * (26 * (R+1)) := by
  have hsum : (∑ i : Fin k, 2^i.val * depth R k i) ≤ 2^k * (R+1) := by
    unfold depth
    rw [Fin.sum_univ_eq_sum_range (fun j => 2^j * (R + (k - 1 - j)))]
    exact weighted_depth_range R k
  have hle : k ≤ R * 2^k * (R+1) :=
    k.lt_two_pow_self.le.trans ((Nat.le_mul_of_pos_left _ hR).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos R)))
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin]
  calc
    _ = k * 16 + 10 * R * (∑ i : Fin k, 2^i.val * depth R k i) := by
      rw [mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    _ ≤ (R * 2^k * (R+1)) * 16 + 10 * R * (2^k * (R+1)) := by gcongr
    _ = _ := by ring

theorem expansion_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    expansionCost Subtype.val (bands R k) (depth R k) t ≤
      (edge R k : ℝ) ^ (26 * (R+1) * m) := by
  have hd (i : Fin k) : 0 < density Subtype.val (bands R k i) :=
    density_pos (fun p => (index_prime p).two_le) _
  refine (prod_le_prod₀ (fun i _ => mul_nonneg (inv_pos.mpr (pow_pos (hd i) t)).le
    (pow_nonneg (cost_nonneg _ _ _) t)) (fun i _ => bands_cost_normalized hR i t)).trans ?_
  rw [prod_pow_eq_pow_sum, ← sum_mul, edge, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← mul_assoc]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (total_depth hR k) ht)

end Chowla.Sieve
