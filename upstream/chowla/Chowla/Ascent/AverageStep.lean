module

public import Chowla.Ascent.State
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Averaging a fresh stage, conditionally and jointly -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q) (u : Cut)

theorem risk_A_nonneg (x : Label (s.stage j)) (z : State) :
    0 ≤ risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a := by
  rw [← risk_extra]
  exact expect_nonneg (fun c _ => risk_nonneg u _ (z.w.row_bdd _ c)
    (fun n => mul_nonneg (z.w.nonneg _) (Fixed.U_nonneg _ c n)) z.a)

theorem one_stage (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) :
    ∃ z' : Label (s.stage j) → State,
      (∀ x, (z' x).Valid Q B₀ (j+1)) ∧
      (∀ x, Advances s z (z' x) j x) ∧
      √(∑ x, prior (s.stage j) x * (z' x).error u) ≤
        Sample.Schedule.L Q * √(z.error u) +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  choose z' hv ha he using next_one s u hQ hb hb' hj hz
  refine ⟨z', hv, ha, ?_⟩
  have hm := risk_over_bins u z.w z.a (s.stage_separate j) (s.stage_coprime j hz.primes)
    (Nat.mul_pos (by decide : 0 < 128) hz.pos) (hz.pos.trans_le hz.time) (s.stage_budget j)
  have h := weighted_rms_le (StageBins.prior_nonneg (s.stage j)) (StageBins.prior_sum _)
    (fun x => (z' x).error_nonneg u) (fun x => risk_A_nonneg s u x z)
    (zero_le_one.trans (L_ge_one Q)) (toll_nonneg Q j) he (z.error_nonneg u) hm
  rwa [mul_add, add_assoc] at h

theorem recurrence (Q j : ℕ) (ε : ℝ) :
    e Q ε (j+1) =
      Sample.Schedule.L Q * e Q ε j +
        (Sample.Schedule.L Q * extraToll Q j + toll Q j) := by
  rw [e, toll, extraToll]
  ring

variable {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State) {ε : ℝ}

theorem next_many (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Y → Label (s.stage j) → State,
      (∀ y x, (Z' y x).Valid Q B₀ (j+1)) ∧
      (∀ y x, Advances s (Z y) (Z' y x) j x) ∧
      √(∑ y, p y * ∑ x, prior (s.stage j) x * (Z' y x).error u) ≤
        e Q ε (j+1) := by
  choose Z' hv ha herr using fun y => one_stage s u hQ hb hb' hj (hz y)
  refine ⟨Z', hv, ha, ?_⟩
  have hK := zero_le_one.trans (L_ge_one Q)
  have hE := add_nonneg (mul_nonneg hK (extraToll_nonneg Q j)) (toll_nonneg Q j)
  rw [recurrence]
  exact (weighted_rms hp hn (fun y => sum_nonneg fun x _ =>
    mul_nonneg (StageBins.prior_nonneg _ _) ((Z' y x).error_nonneg u))
    (fun y => (Z y).error_nonneg u) hK hE herr).trans
      (add_le_add (mul_le_mul_of_nonneg_left he hK) le_rfl)

end Chowla.Ascent.State
