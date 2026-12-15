module

public import Chowla.Witness.Gain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # A dyadic budget for concatenation

A lower bound of 2^(-u) on the mean row energy yields a full-interval
norm at least 2^(-A (u+1)), as soon as the prime scale and the ratio
N/P² are sufficiently large. Here A depends only on the order.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M b : ℕ} {f : ℤ → ℂ}

private theorem log_ratio (hP : 2 ^ (2*b) ≤ P) :
    8 * Real.log P / P ≤ 16 * (2⁻¹ : ℝ) ^ b := by
  let x := (2 : ℝ)^b
  have hx : 0 < x := by unfold x; positivity
  have h : x^2 ≤ (P : ℝ) := by
    rw [Nat.mul_comm, pow_mul] at hP
    unfold x
    exact_mod_cast hP
  have hp : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) h
  have hx' : x ≤ (P : ℝ) / x := (le_div_iff₀ hx).mpr (by rwa [← pow_two])
  have hl := Real.log_le_sub_one_of_pos (div_pos hp hx)
  rw [Real.log_div hp.ne' hx.ne'] at hl
  have hl' : Real.log P ≤ 2 * ((P : ℝ) / x) := by
    linarith [Real.log_le_sub_one_of_pos hx]
  rw [inv_pow, ← div_eq_mul_inv]
  change 8 * Real.log P / P ≤ 16 / x
  rw [div_le_iff₀ hp]
  exact le_trans (mul_le_mul_of_nonneg_left hl' (by norm_num : (0:ℝ) ≤ 8))
    (le_of_eq (by ring))

private theorem square_ratio (hp : 0 < P) (hN : 2 ^ b * P^2 ≤ N) :
    32 * (P : ℝ)^2 / N ≤ 32 * (2⁻¹ : ℝ)^b := by
  have h : (2 : ℝ)^b * P^2 ≤ N := by exact_mod_cast hN
  have hn : (0 : ℝ) < N := lt_of_lt_of_le (by positivity) h
  rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 32))

theorem error_dyadic (s : ℕ) (hP : 2 ^ (2*b) ≤ P) (hN : 2 ^ b * P^2 ≤ N) :
    joinError s N P ≤ (48 * cost s) * (2⁻¹ : ℝ)^b := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine le_trans (mul_le_mul_of_nonneg_left
    (add_le_add (square_ratio hp hN) (log_ratio hP)) (cost_nonneg s)) ?_
  exact le_of_eq (by ring)

theorem gain_dyadic (s : ℕ) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ u : ℕ,
      (1 + 48 * cost s) * (2⁻¹ : ℝ) ^ (A*(u+1)) ≤ joinedGain s ((2⁻¹ : ℝ)^u) := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ((1 + 48 * cost s) * (2 * joinLoss s))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨k+joinPower s+34, by omega, ?_⟩
  intro u
  have h : k + u * joinPower s ≤ (k+joinPower s+34)*(u+1) := by nlinarith
  have hc := cost_nonneg s
  have hl := joinLoss_pos s
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
      (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) h) (by positivity : 0 ≤ 1 + 48 * cost s)).trans ?_
  rw [joinedGain, le_div_iff₀ (by positivity), pow_add, inv_pow 2 k, pow_mul]
  calc
    _ = ((1 + 48 * cost s) * (2 * joinLoss s) / (2:ℝ)^k) *
          (((2⁻¹ : ℝ)^u) ^ joinPower s) := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hk.le)

/-- Error absorption and the full Gowers norm, uniformly over the signal
    precision and all admissible lengths. -/
theorem join_dyadic (hs : 0 < s) :
    ∃ A : ℕ, 34 ≤ A ∧ ∀ {u N P M : ℕ} {f : ℤ → ℂ},
      2^(2*(A*(u+1))) ≤ P → 2^(A*(u+1)) * P^2 ≤ N →
      Supported N f → (∀ x, ‖f x‖ ≤ 1) → 0 < M → M ≤ N → N ≤ P*M →
      (2⁻¹ : ℝ)^u ≤ rows s M (primes P) f →
      (2⁻¹ : ℝ)^(A*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  obtain ⟨A,hA,h⟩ := gain_dyadic s
  refine ⟨A,hA,?_⟩
  intro u N P M f hp hn hf hu hM hMN hcover hrow
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by omega : 34 ≤ 2*(A*(u+1)))).trans hp)
  have hn' : 4 * P ≤ N := by
    have h₁ : 4 ≤ (2:ℕ)^(A*(u+1)) := (show 4 ≤ (2:ℕ)^2 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h₂ : P ≤ P^2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)
    exact (Nat.mul_le_mul h₁ h₂).trans hn
  have hc := cost_nonneg s
  have hgain := h u
  rw [add_mul, one_mul] at hgain
  refine (le_trans (le_add_of_nonneg_right (by positivity)) hgain).trans
    (high_rows hs hp' hn' hf hu hM hMN hcover (by positivity) hrow ?_)
  exact (error_dyadic s hp hn).trans ((le_add_of_nonneg_left (by positivity)).trans hgain)

end Chowla.Witness
