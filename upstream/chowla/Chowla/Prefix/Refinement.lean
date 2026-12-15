module

public import Chowla.Prefix.Candidate
public import Chowla.Ascent.FitLimit
import Mathlib.Tactic.FieldSimp

/-! # Fixing the fit after all scale choices

The prime-row records may still depend on the refined fit. The conclusion
chooses a single fit and all its records at the same time. Arbitrarily
small tolerances are allowed because the modulus is fixed first.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Filter
open Chowla.Entropy.StageBins (Label)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ e : ℝ} {u : Cut} {N : ℕ}
  (hw : Sample.SeedWeights A U V δ Q)

/-- Fitted messages with an explicit count and mean error. -/
def Messages (u : Cut) (B e : ℝ) (Y : Obs) : Prop :=
  ∃ (σ : Label s → Type) (_ : ∀ a, Fintype (σ a))
    (R : Combine.Records (G.family (ofWeights hw)) B σ),
    (∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P) ∧ R.meanBefore u Y ≤ e

/-- Any eventual bound for the messages in the fit limit yields a candidate
with an actual ordinary prediction. -/
theorem candidate_of_eventual (hN : N ≤ K) (hε : 0 < ε) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (he : ∀ᶠ Y in (Ascent.fits u : Filter Obs), G.Messages hw u B e Y) :
    Combine.Candidate u ε N e := by
  let t := ε / ((3*K).factorial : ℝ)
  have hm : (0:ℝ) < (3*K).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*K).factorial : ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit := Ascent.eventually_fit u (K*P*32) (pow_pos ht 2)
  obtain ⟨Y, hf, σ, hσ, R, hrecord, herr⟩ := (hfit.and he).exists
  have htime (a : Label s) : G.T a * P * 32 ≤ K * P * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le a).trans (G.length a)))
  exact G.candidate hw R hN hδ hbudget hc hrecord hf htime ht.le hprec herr

end Scale

end Chowla.Prefix
