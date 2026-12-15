module

public import Chowla.Witness.Family
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Scale bookkeeping for the direct and inverse estimates -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {a b c : ℕ}

/-- The precision 5z + c compensates for density exp(2z) and the
    squared signal required by minimax. -/
theorem exp_pairing_budget (c : ℕ) {z : ℝ} (hz : 100 ≤ z) :
    4 * exp (2*z) * exp (-(5*z+c)) ≤ exp (-z)^2 / 4 := by
  have h₁ : (16:ℝ) ≤ exp z := by linarith [add_one_le_exp z]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4)]
  calc
    _ = 16 * exp (2*z) * exp (-(5*z+c)) := by ring
    _ ≤ exp z * exp (2*z) * exp (-(5*z+c)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, ← exp_add, sq, ← exp_add, exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) c]

/-- A common exponent absorbs every inverse estimate up to order-bound b. -/
theorem source_scale (c b : ℕ) (ha : 2 ≤ a) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {z : ℝ} {d : ℕ}, 100 ≤ z → 2 ≤ d → d ≤ b →
      let t := (5*z+c+a)^a
      let q := (t+1+d)^d
      2 ≤ t ∧ t ≤ (z+C)^C ∧ 2 ≤ q ∧ q ≤ (z+C)^C := by
  let C := c + a + b + (2*a+1)*b + 10
  refine ⟨C,by unfold C; omega,?_⟩
  intro z d hz hd hdb t q
  have hca : (c:ℝ) + a ≤ C := by exact_mod_cast (show c+a ≤ C by unfold C; omega)
  have hdc : (d:ℝ) ≤ C := by exact_mod_cast (show d ≤ C by unfold C; omega)
  have hx : (6:ℝ) ≤ z+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx' : (1:ℝ) ≤ z+C := by linarith
  have ht : 2 ≤ t := by
    have h : (2:ℝ) ≤ 5*z+c+a := by
      linarith [Nat.cast_nonneg (α := ℝ) c, Nat.cast_nonneg (α := ℝ) a]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have ht' : t ≤ (z+C)^(2*a) := by
    rw [pow_mul]
    have h : 5*z+c+a ≤ (z+C)^2 := calc
      _ ≤ 6*(z+C) := by linarith [Nat.cast_nonneg (α := ℝ) C]
      _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_right hx (by linarith)
    have h₀ : 0 ≤ z := by linarith
    exact pow_le_pow_left₀ (by positivity) h _
  have hq : 2 ≤ q := by
    have h : (2:ℝ) ≤ t+1+d := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h.trans (le_self_pow₀ (by linarith) (by omega))
  have hcb : 2*a+1 ≤ (2*a+1)*b := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨ht, ht'.trans (pow_le_pow_right₀ hx' (by unfold C; omega)), hq, ?_⟩
  have h₁ : (1:ℝ) + d ≤ (z+C)^(2*a) :=
    (show (1:ℝ) + d ≤ z+C by linarith).trans (le_self_pow₀ hx' (by omega))
  have h₂ : t + 1 + d ≤ (z+C)^(2*a+1) := calc
    _ ≤ 2 * (z+C)^(2*a) := by linarith
    _ ≤ (z+C) * (z+C)^(2*a) := mul_le_mul_of_nonneg_right
      (by linarith) (pow_nonneg (by linarith) _)
    _ = _ := (pow_succ' _ _).symm
  have h₃ : (2*a+1)*d ≤ C :=
    (Nat.mul_le_mul_left _ hdb).trans (by unfold C; omega)
  refine le_trans (pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) h₂ d) ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ hx' h₃

end Chowla.Witness
