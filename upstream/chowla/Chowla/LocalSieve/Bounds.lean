module

public import Chowla.LocalSieve.Budget
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A single enlargement for the large sieve budget

When Q and the inverse tolerance are bounded by exp u, the log of the
required base length is bounded by a fixed polynomial in u. The prime
band only enters through its logarithm.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace Chowla.LocalSieve

variable {u T : ℝ} {D H₀ Q P : ℕ}

theorem radius_bound (hu : 0 ≤ u) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u)
    (ht' : 0 ≤ T) : 8*(Q:ℝ)*T ≤ exp ((u+2)^3) := by
  calc
    _ ≤ exp 8 * exp u * exp u :=
      mul_le_mul (mul_le_mul (by linarith only [add_one_le_exp 8]) hq
        (Nat.cast_nonneg _) (exp_pos _).le) ht ht' (by positivity)
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, exp_le_exp]
      linarith only [hu,sq_nonneg u,pow_nonneg hu 3]

private theorem enlarge (hu : 0 ≤ u) (hD : 2 ≤ D) :
    2 * (524288 + 7*u + (u+D)^D) ≤ (u + (D+10 : ℕ))^(D+10) := by
  let w := u + (D+10 : ℕ)
  have hw : 10 ≤ w := by unfold w; push_cast; linarith only [hu,Nat.cast_nonneg D (α := ℝ)]
  have hw' : 1 ≤ w := by linarith only [hw]
  have h₁ : 1 ≤ w^D := one_le_pow₀ hw'
  have h₂ : u ≤ w^D :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (D+10))).trans
      (le_self_pow₀ hw' (by omega))
  have h₃ : (u+D)^D ≤ w^D :=
    pow_le_pow_left₀ (by positivity)
      (by unfold w; push_cast; linarith) _
  have h₄ : 2000000 ≤ w^10 :=
    (by norm_num : (2000000:ℝ) ≤ 10^10).trans (pow_le_pow_left₀ (by norm_num) hw _)
  change _ ≤ w^(D+10)
  rw [pow_add]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h₄ (zero_le_one.trans h₁)]

theorem room_of_power (hu : 0 ≤ u) (hD : 2 ≤ D)
    (h₀ : 1 ≤ H₀) (hq : (Q:ℝ) ≤ exp u) (ht : T ≤ exp u) (ht' : 0 ≤ T)
    (hl : log P ≤ (H₀:ℝ)^(1/5:ℝ))
    (hsize : exp ((u + (D+10 : ℕ))^(D+10)) ≤ H₀) :
    Room P H₀ Q (exp ((u+D)^D)) T := by
  let A := 524288*(Q:ℝ)^3 * exp ((u+D)^D) * T^4
  have hA : A ≤ exp (524288 + 7*u + (u+D)^D) := by
    have hnum : 524288 ≤ exp (524288 : ℝ) := by linarith only [add_one_le_exp 524288]
    calc
      _ ≤ exp 524288 * (exp u)^3 * exp ((u+D)^D) * (exp u)^4 :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right
            (mul_le_mul hnum (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _) (by positivity)
              (exp_pos _).le) (exp_pos _).le)
          (pow_le_pow_left₀ ht' ht _) (by positivity) (by positivity)
      _ = _ := by
        rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add, ← exp_add]
        congr 1
        push_cast
        ring
  have hsq : A^2 ≤ (H₀:ℝ) := by
    apply (pow_le_pow_left₀ (by unfold A; positivity) hA 2).trans
    rw [← exp_nat_mul, Nat.cast_ofNat]
    exact (exp_le_exp.mpr (enlarge hu hD)).trans hsize
  have hlog : log P ≤ √(H₀:ℝ) := by
    rw [sqrt_eq_rpow]
    exact hl.trans (rpow_le_rpow_of_exponent_le (by exact_mod_cast h₀) (by norm_num))
  have hA' : 0 ≤ A := by unfold A; positivity
  have hroot : A ≤ √(H₀:ℝ) := (le_sqrt hA' (Nat.cast_nonneg _)).mpr hsq
  exact ((mul_le_mul_of_nonneg_left hlog hA').trans
    (mul_le_mul_of_nonneg_right hroot (sqrt_nonneg _))).trans_eq
      (mul_self_sqrt (Nat.cast_nonneg _))

end Chowla.LocalSieve
