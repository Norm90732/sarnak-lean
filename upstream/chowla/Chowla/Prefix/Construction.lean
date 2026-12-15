module

public import Chowla.Prefix.Costs
public import Chowla.Prefix.Refinement
public import Chowla.Bins.Geometry
import Mathlib.Tactic.Linarith

/-! # The concrete prefix in the paired prime construction

The family below uses exactly the initial seed, scheduled slots, products
of rounded stage lengths, and one common suffix prime band. It has no input
hypotheses about the number of labels or the size of the public record.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ B₀ e : ℝ} {cut : Cut}

/-- All the scale hypotheses for the prefix follow from the slot bounds. -/
def scale (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) :
    Scale (slots s) Q P (cutoff Q) :=
  Block.scale (slots s) (step_range a) (s.block_separate _) s.ranges.hQ
    (s.block_lower _) (top s.ranges hp) (length s)
    (fun b c j => s.stage_d_le j.val (fun i => b (j,i)) (fun i => c (j,i)))

/-- The time and dictionary lengths are the initial lengths multiplied
by the same product of rounded stage factors. -/
theorem scale_lengths (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (b : Label (slots s)) :
    (scale a s hp).T b = Q * Block.step (chosen (slots s) b) ∧
    (scale a s hp).H b = Q^2 * Block.step (chosen (slots s) b) :=
  ⟨rfl,rfl⟩

theorem scale_weight (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z =
      Divisors.W A U V z * Fixed.L (chosen (slots s) b) z :=
  rfl

theorem scale_bound (a : Large Q) (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s)) (z : ℕ) :
    ((scale a s hp).family (ofWeights hw)).W b z ≤ B Q (V / Divisors.mass A) (h Q) :=
  ((scale a s hp).weight_bound hw b z).trans (cap a s b (zero_le_one.trans hw.capLo))

/-- Uniform numerical conditions on the initial scale. They do not
depend on the fitted prediction or the suffix choices. -/
structure Ready (N Q : ℕ) (ε : ℝ) : Prop where
  large : Large Q
  start : N ≤ Q
  budget : ∀ s : Bins.Supply Q, exp (StageBins.budget (slots s)) - 1 ≤ ε^2
  comparison : ∀ (B₀ : ℝ) (P : ℕ), 1 ≤ B₀ → B₀ ≤ Sample.cap₀ Q →
    cutoff Q ^ 6 ≤ P → (P:ℝ) ≤ X Q (n Q) →
    Combine.Costs P (cutoff Q) (B Q B₀ (h Q)) Q ε

theorem ready_eventually (N : ℕ) (hε : 0 < ε) : ∀ᶠ Q in atTop, Ready N Q ε := by
  filter_upwards [large, eventually_ge_atTop N, budget_eventually hε, costs_eventually hε]
    with Q ha hN hb hc
  exact ⟨ha, hN, hb, hc⟩

theorem Ready.start_le (a : Ready N Q ε) : N ≤ cutoff Q :=
  a.start.trans ((by rw [sq]; exact Nat.le_mul_self Q : Q ≤ Q^2).trans
    (cutoff_lower a.large.ranges))

theorem Ready.mass (a : Ready N Q ε) (cut : Cut)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P)
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε) :
    ((scale a.large s hp).family (ofWeights hw)).Mass ε :=
  (scale a.large s hp).mass_of_weights hw cut hδ (a.budget s)

/-- At each fixed suffix the remaining row estimate can be proved along
the simultaneous refinement filter. No particular accuracy is required
until extracting the final prediction. -/
theorem Ready.candidate (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s hp).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) e Y) :
    Combine.Candidate cut ε N e :=
  (scale a.large s hp).candidate_of_eventual hw a.start_le hε hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi hp hX) he

end Scheduled

end Chowla.Prefix
