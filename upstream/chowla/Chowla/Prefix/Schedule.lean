module

public import Chowla.Prefix.Block
public import Chowla.Sample.Large
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Prefix costs on the ordinary schedule

The prefix reciprocal budget goes to zero uniformly over all choices of
bins. The cap is the product of the stage caps with the initial cap.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
namespace Block

variable {Q r : ℕ}

/-- Quantitative reciprocal budget using only the lower bound on each slot. -/
theorem early_budget (a : Large Q) (s : Fin (h Q) × Fin (k Q) → Slot)
    (hs : ∀ i, log (u Q)^10 ≤ (s i).V) :
    StageBins.budget s ≤ 4848 / log (u Q) := by
  have hw := a.wq
  refine (budget_le s (by positivity) hs).trans ?_
  rw [div_le_div_iff₀ (by positivity) hw]
  have h₁ := mul_le_mul a.hhi a.khi (Nat.cast_nonneg (k Q)) (by positivity)
  have h₂ := pow_le_pow_right₀ a.w1 (show 3 ≤ 10 by decide)
  linarith only [mul_le_mul_of_nonneg_right h₁ hw.le, h₂]

/-- A single threshold for Q suffices, independently of the slots chosen. -/
theorem early_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Fin (h Q) × Fin (k Q) → Slot,
      (∀ i, log (u Q)^10 ≤ (s i).V) →
      exp (StageBins.budget s) - 1 ≤ ε^2 := by
  have he : 0 < log (ε^2 + 1) := log_pos (by linarith only [sq_pos_of_pos hε])
  filter_upwards [large, log_u_atTop.eventually_ge_atTop (4848 / log (ε^2 + 1))]
    with Q a hw s hs
  rw [sub_le_iff_le_add]
  have ht : 4848 / log (u Q) ≤ log (ε^2+1) := by
    rw [div_le_iff₀ a.wq, mul_comm]
    exact (div_le_iff₀ he).mp hw
  exact (exp_le_exp.mpr ((early_budget a s hs).trans ht)).trans_eq (exp_log (by positivity))

theorem B_eq (Q : ℕ) (B₀ : ℝ) (r : ℕ) :
    B Q B₀ r = B₀ * ∏ j : Fin r, (R Q j.val)^2 := by
  induction r with
  | zero => simp [B]
  | succ r ih =>
    rw [B_succ, ih, Fin.prod_univ_castSucc, ← mul_assoc]
    rfl

theorem cap_eq (b : Fin r × Fin (k Q) → Bin) :
    Fixed.cap b = ∏ j : Fin r, Fixed.cap (fun i => b (j,i)) :=
  Fintype.prod_prod_type (fun x => (b x).cap)

theorem cap_le (b : Fin r × Fin (k Q) → Bin) {B₀ : ℝ} (hB : 0 ≤ B₀)
    (hc : ∀ j : Fin r, Fixed.cap (fun i => b (j,i)) ≤ R Q j.val) :
    B₀ * (Fixed.cap b)^2 ≤ B Q B₀ r := by
  rw [B_eq, cap_eq, ← prod_pow]
  exact mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => sq_nonneg _)
      (fun j _ => pow_le_pow_left₀ (Fixed.cap_pos _).le (hc j) 2)) hB

end Block

end Chowla.Prefix
