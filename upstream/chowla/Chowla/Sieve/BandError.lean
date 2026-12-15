module

public import Chowla.Sieve.Bands
public import Chowla.Sieve.Bounds
public import Mathlib.Data.Fin.Rev
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Summing the model error over all bands

The truncation depth grows towards the smaller primes. Its error
and the local two-form errors give two geometric series in opposite
orders. The resulting bound is uniform in the number of bands. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {R k m t : ℕ}

lemma bands_recip (hR : 0 < R) (i : Fin k) :
    (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) ≤ 4 :=
  band_recip hR (edge_mono R i.isLt)

lemma bands_inv_density (hR : 0 < R) (i : Fin k) :
    (density Subtype.val (bands R k i))⁻¹ ≤ (2 : ℝ)^16 := by
  refine (inv_density_bound Subtype.val _ (fun p _ => (index_prime p).two_le)).trans ?_
  calc
    _ ≤ Real.exp ((8 : ℕ) * (1 : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [bands_recip hR i]
    _ = Real.exp 1 ^ 8 := Real.exp_nat_mul _ _
    _ ≤ (4 : ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos 1).le
      (Real.exp_one_lt_three.le.trans (by norm_num)) _
    _ = _ := by norm_num

lemma bands_mgf (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∏ p ∈ bands R k i, (1 + (4 : ℝ)^t * (t * (p.val : ℝ)⁻¹))) ≤
      Real.exp (4^m * (m * (4 : ℝ))) := by
  refine (Real.prod_one_add_le_exp_sum _ (f := fun p : PrimesTo (edge R k) => (4 : ℝ)^t *
    (t * (p.val : ℝ)⁻¹)) (fun p => by positivity)).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← mul_sum, ← mul_sum]
  have hs := bands_recip hR i
  have hns : 0 ≤ ∑ p ∈ bands R k i, (p.val : ℝ)⁻¹ :=
    sum_nonneg (fun _ _ => by positivity)
  exact mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
    (mul_le_mul (by exact_mod_cast ht) hs hns (by positivity)) (by positivity) (by positivity)

lemma exp_index (hR : 0 < R) (j : ℕ) : R + j ≤ R * 2^j := by
  have h := Nat.mul_le_mul_left R (show j+1 ≤ 2^j from j.lt_two_pow_self)
  rw [Nat.mul_add, Nat.mul_one] at h
  have h' : j ≤ R * j := Nat.le_mul_of_pos_left _ hR
  omega

lemma bands_second (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    (∑ p ∈ bands R k i, (t : ℝ)^2 * ((p.val : ℝ)⁻¹)^2) ≤
      (m : ℝ)^2 * 4 * (2⁻¹ : ℝ)^(R+i.val) := by
  have hhalf (p) (hp : p ∈ bands R k i) :
      (p.val : ℝ)⁻¹ ≤ (2⁻¹ : ℝ)^(R+i.val) := by
    rw [inv_pow]
    apply (inv_le_inv₀ (by have := (index_prime p).pos; positivity) (by positivity)).mpr
    exact_mod_cast (Nat.pow_le_pow_right (by decide : (0:ℕ)<2)
      (exp_index hR i.val)).trans ((mem_band p).mp hp).1.le
  calc
    _ ≤ ∑ p ∈ bands R k i, (m : ℝ)^2 * (p.val : ℝ)⁻¹ * (2⁻¹ : ℝ)^(R+i.val) := by
      refine sum_le_sum fun p hp => ?_
      rw [sq ((p.val : ℝ)⁻¹), ← mul_assoc]
      gcongr
      exact hhalf p hp
    _ = (m : ℝ)^2 * (∑ p ∈ bands R k i, (p.val : ℝ)⁻¹) * (2⁻¹ : ℝ)^(R+i.val) := by
      rw [← sum_mul, ← mul_sum]
    _ ≤ _ := by gcongr; exact bands_recip hR i

/-- A constant depending only on the number of vertices. -/
def localConstant (m : ℕ) : ℝ :=
  (2 : ℝ)^(16*m) * (Real.exp (4^m * (m * (4 : ℝ))) + m^2 * 4)

lemma localConstant_nonneg (m : ℕ) : 0 ≤ localConstant m := by unfold localConstant; positivity

lemma bands_error (hR : 0 < R) (ht : t ≤ m) (i : Fin k) :
    blockError Subtype.val (bands R k i) (depth R k i) t ≤
      localConstant m * ((2⁻¹ : ℝ)^(depth R k i) + (2⁻¹ : ℝ)^(R+i.val)) := by
  let D := density Subtype.val (bands R k i)
  have hD : 0 < D := density_pos (fun p => (index_prime p).two_le) _
  have hpow : (D ^ t)⁻¹ ≤ (2 : ℝ)^(16*m) := by
    rw [← inv_pow, pow_mul]
    exact (pow_le_pow_left₀ (inv_pos.mpr hD).le (bands_inv_density hR i) t).trans
      (pow_le_pow_right₀ (by norm_num) ht)
  unfold blockError localConstant
  rw [mul_assoc ((2 : ℝ)^(16*m))]
  refine mul_le_mul hpow ?_ ?_ (by positivity)
  · rw [div_eq_mul_inv, ← inv_pow]
    have hhalf : (2⁻¹ : ℝ)^(2*depth R k i) ≤ (2⁻¹ : ℝ)^(depth R k i) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
    have he := mul_le_mul (bands_mgf hR ht i) hhalf (by positivity) (Real.exp_pos _).le
    refine (add_le_add he (bands_second hR ht i)).trans ?_
    rw [add_mul, mul_add, mul_add]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))
  · exact add_nonneg (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
      (sum_nonneg fun _ _ => by positivity)

lemma half_sum (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(R+i.val)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  simp only [pow_add]
  rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => (2⁻¹ : ℝ)^j), mul_comm 2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [geom_sum_mul_neg (2⁻¹ : ℝ) k, show 0 ≤ (2⁻¹ : ℝ)^k by positivity]

lemma half_sum_rev (R k : ℕ) :
    (∑ i : Fin k, (2⁻¹ : ℝ)^(depth R k i)) ≤ 2 * (2⁻¹ : ℝ)^R := by
  have he := Equiv.sum_comp (Fin.revPerm : Equiv.Perm (Fin k))
    (fun i => (2⁻¹ : ℝ)^(R+i.val))
  have hd (i : Fin k) : depth R k i = R + (Fin.revPerm i).val := by
    show R + (k - 1 - i.val) = R + (Fin.rev i).val
    rw [Fin.val_rev]
    omega
  simp only [hd]
  exact he.le.trans (half_sum R k)

lemma total_error (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    (∑ i : Fin k, blockError Subtype.val (bands R k i) (depth R k i) t) ≤
      4 * localConstant m * (2⁻¹ : ℝ)^R := by
  refine (sum_le_sum (fun i _ => bands_error hR ht i)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have hh := mul_le_mul_of_nonneg_left (add_le_add (half_sum_rev R k) (half_sum R k))
    (localConstant_nonneg m)
  linarith

lemma blockError_nonneg {κ : Type*} {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r t : ℕ) : 0 ≤ blockError q B r t := by
  unfold blockError
  have := density_pos hq B
  exact mul_nonneg (by positivity) (add_nonneg
    (div_nonneg (prod_nonneg fun _ _ => by positivity) (by positivity))
    (sum_nonneg fun _ _ => by positivity))

def modelConstant (m : ℕ) : ℝ := 4 * localConstant m * Real.exp (4 * localConstant m)

theorem model_bound (hR : 0 < R) (ht : t ≤ m) (k : ℕ) :
    modelError Subtype.val (bands R k) (depth R k) t ≤ modelConstant m * (2⁻¹ : ℝ)^R := by
  let C := 4 * localConstant m
  let a := (2⁻¹ : ℝ)^R
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (localConstant_nonneg _)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have h1 := Real.prod_one_add_le_exp_sum univ
    (fun i : Fin k => blockError_nonneg (fun p => (index_prime p).two_le)
      (bands R k i) (depth R k i) t)
  have h2 := h1.trans (Real.exp_le_exp.mpr (total_error hR ht k))
  have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(C*a))) (Real.exp_pos (C*a)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h3
  have h4 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC ha')) (mul_nonneg hC ha)
  unfold modelError
  change _ ≤ C * Real.exp C * a
  change _ ≤ Real.exp (C*a) at h2
  linarith

end Chowla.Sieve
