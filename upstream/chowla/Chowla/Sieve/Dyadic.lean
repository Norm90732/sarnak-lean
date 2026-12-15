module

public import Chowla.Sieve.Euler
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # A uniform reciprocal-prime bound on a band from x to its square -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def recip (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (p : ℝ)⁻¹

lemma recip_sub {a b : ℕ} (h : a ≤ b) :
    recip b - recip a = ∑ p ∈ Nat.primesLE b \ Nat.primesLE a, (p : ℝ)⁻¹ := by
  unfold recip
  rw [← sum_sdiff (Nat.primesLE_mono h), add_sub_cancel_right]

lemma dyadic_recip {m : ℕ} (hm : 0 < m) :
    recip (2^(m+1)) - recip (2^m) ≤ 4 / m := by
  let T := Nat.primesLE (2^(m+1)) \ Nat.primesLE (2^m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have h2 : (0 : ℝ) < 2^m := by positivity
  rw [recip_sub (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ m))]
  rw [← mul_le_mul_iff_right₀ (mul_pos (mul_pos h2 hm') hlog), mul_sum]
  calc
    _ ≤ ∑ p ∈ T, Real.log p := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hp
      have hlt : 2^m < p := lt_of_not_ge (fun hle =>
        hp2 (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE hp1⟩))
      have hle : (2 : ℝ)^m ≤ p := by exact_mod_cast hlt.le
      have hpl : (0 : ℝ) < p := h2.trans_le hle
      calc
        _ ≤ (p : ℝ) * m * Real.log 2 * (p : ℝ)⁻¹ := by gcongr
        _ = Real.log ((2 : ℝ)^m) := by rw [Real.log_pow]; field_simp
        _ ≤ _ := Real.log_le_log h2 hle
    _ ≤ ∑ p ∈ Nat.primesLE (2^(m+1)), Real.log p := by
      exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))
    _ = Chebyshev.theta ((2^(m+1) : ℕ) : ℝ) :=
      (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * ((2^(m+1) : ℕ) : ℝ) :=
      Chebyshev.theta_le_log4_mul_x (by positivity)
    _ = _ := by
      push_cast
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, pow_succ]
      push_cast
      field_simp

lemma recip_band_aux {m : ℕ} (hm : 0 < m) (d : ℕ) :
    recip (2^(m+d)) - recip (2^m) ≤ d * (4 / (m : ℝ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h := dyadic_recip (m := m+d) (by omega)
    have h' : (4 : ℝ) / (↑(m+d) : ℝ) ≤ 4 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (by exact_mod_cast Nat.le_add_right m d)
    rw [← add_assoc, Nat.cast_succ]
    linarith

theorem recip_band {m : ℕ} (hm : 0 < m) :
    recip (2^(2*m)) - recip (2^m) ≤ 4 := by
  rw [two_mul]
  refine (recip_band_aux hm m).trans ?_
  field_simp
  exact le_rfl

lemma recip_prefix (m : ℕ) :
    recip (2^(m+1)) ≤ 1 + 4 * (harmonic m : ℝ) := by
  induction m with
  | zero =>
    have h : Nat.primesLE 2 = {2} := by decide
    norm_num [recip, h]
  | succ m ih =>
    have h := dyadic_recip (m := m+1) (Nat.succ_pos m)
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [div_eq_mul_inv] at h
    linarith

lemma inv_density_bound {κ : Type*} (q : κ → ℕ) (B : Finset κ)
    (hq : ∀ p ∈ B, 2 ≤ q p) :
    (density q B)⁻¹ ≤ Real.exp (2 * ∑ p ∈ B, (q p : ℝ)⁻¹) := by
  rw [density, ← prod_inv_distrib, mul_sum]
  refine le_trans ?_ (Real.prod_one_add_le_exp_sum B
    (f := fun p => 2 * (q p : ℝ)⁻¹) (fun _ => by positivity))
  have hhalf (p : κ) (hp : p ∈ B) : (q p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ :=
    by simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
         (show (2 : ℝ) ≤ q p by exact_mod_cast hq p hp)
  refine prod_le_prod₀ ?_ ?_
  · intro p hp
    have h := hhalf p hp
    exact inv_nonneg.mpr (by linarith)
  · intro p hp
    have h := hhalf p hp
    rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - (q p : ℝ)⁻¹)]
    nlinarith [show (0 : ℝ) ≤ (q p : ℝ)⁻¹ by positivity]

theorem inv_density_prefix {R : ℕ} (hR : 0 < R) :
    (density id (Nat.primesLE (2^R)))⁻¹ ≤ Real.exp 10 * (R : ℝ)^8 := by
  have h1 := recip_prefix R
  have h2 : recip (2^R) ≤ recip (2^(R+1)) :=
    sum_le_sum_of_subset_of_nonneg
      (Nat.primesLE_mono (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (Nat.le_succ R)))
      (fun _ _ _ => by positivity)
  refine (inv_density_bound id _ (fun _ hp => (Nat.prime_of_mem_primesLE hp).two_le)).trans ?_
  change Real.exp (2 * recip (2^R)) ≤ _
  calc
    _ ≤ Real.exp (10 + (8 : ℕ) * Real.log (R : ℝ)) := by
      apply Real.exp_le_exp.mpr
      push_cast
      linarith [harmonic_le_one_add_log R]
    _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by positivity)]

end Chowla.Sieve
