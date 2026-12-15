module

public import Chowla.Prefix.Schedule
public import Chowla.Prefix.Candidate
public import Chowla.Bins.Supply
public import Chowla.Sample.Loss
import Mathlib.Tactic.Linarith

/-! # The prefix cut on the scheduled slots -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scheduled

variable {Q P : ℕ}

/-- The maximum prefix length used as the record budget parameter. -/
abbrev cutoff (Q : ℕ) := ⌊X Q (h Q * k Q)⌋₊

/-- The prefix slots, ordered by stage and by position within the stage. -/
abbrev slots (s : Bins.Supply Q) := s.block (h Q)

theorem cutoff_lower (a : Ranges Q) : Q^2 ≤ cutoff Q := by
  apply Nat.le_floor
  rw [Nat.cast_pow]
  refine le_trans ?_ (a.base.trans (X_mono Q (Nat.zero_le _)))
  exact pow_le_pow_left₀ (Nat.cast_nonneg Q) (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)) 2

theorem cutoff_large (a : Ranges Q) : 200 ≤ cutoff Q := by
  apply Nat.le_floor
  refine le_trans ?_ (a.large.trans (X_mono Q (Nat.zero_le _)))
  norm_num

theorem top (a : Ranges Q) (hp : cutoff Q ^ 6 ≤ P) : 3 * cutoff Q < P := by
  have hk := cutoff_large a
  have h : 3 * cutoff Q < cutoff Q ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le ((Nat.pow_le_pow_right (by omega) (show 2 ≤ 6 by decide)).trans hp)

/-- Every prefix slot has early-slot reciprocal mass. -/
theorem volume (s : Bins.Supply Q) (i : Fin (h Q) × Fin (k Q)) :
    log (u Q)^10 ≤ (slots s i).V := by
  have hi : i.1.val * k Q + i.2.val < h Q * k Q := by
    have hmul := Nat.mul_le_mul_right (k Q) (show i.1.val + 1 ≤ h Q from i.1.isLt)
    rw [Nat.succ_mul] at hmul
    exact (Nat.add_lt_add_left i.2.isLt _).trans_le hmul
  simpa only [v, ite_eq_left hi] using s.volume (i.1.val * k Q + i.2.val)

/-- The same initial threshold works for every possible supply of slots. -/
theorem budget_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q in atTop, ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2 := by
  filter_upwards [Block.early_eventually hε] with Q h s
  exact h (slots s) (volume s)

theorem step_range (a : Large Q) : Sample.Schedule.L Q ^ h Q ≤ 3/2 :=
  (pow_le_pow_right₀ (L_ge_one Q) a.hm).trans a.L_m

theorem length (s : Bins.Supply Q) (b : Label (slots s)) :
    Q^2 * Block.step (chosen (slots s) b) ≤ cutoff Q := by
  exact Block.length_le _ ((pow_le_pow_left₀ (Nat.cast_nonneg _)
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num : (1:ℝ) ≤ 2)) 2).trans
    s.ranges.base) (s.block_X _ b)

theorem cap (a : Large Q) (s : Bins.Supply Q) (b : Label (slots s))
    {B₀ : ℝ} (hB : 0 ≤ B₀) :
    B₀ * (Fixed.cap (chosen (slots s) b))^2 ≤ B Q B₀ (h Q) :=
  Block.cap_le _ hB fun j => s.stage_cap j.val (j.isLt.trans_le a.hm) (fun i => b (j,i))

end Scheduled

end Chowla.Prefix
