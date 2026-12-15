module

public import Chowla.Prefix.Sample
public import Chowla.Combine.Scale
import Mathlib.Tactic.Linarith

/-! # From prefix arithmetic and the fitted records to a common prime band

Only the row error depends on the fitted messages. All other requirements
come from the prefix arithmetic, the numerical scales and the common fit.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
  (G : Scale s Q P K)
  {A : Finset ℕ} {U V ε δ B Γ t e : ℝ} {u : Cut} {F N : ℕ} {Y : Obs}
  (hw : Sample.SeedWeights A U V δ Q)
  {σ : Label s → Type} [∀ a, Fintype (σ a)]
  (R : Combine.Records (G.family (ofWeights hw)) B σ)

/-- The row-combining hypotheses from the explicit slot and record data. -/
theorem inputs (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε) :
    R.Inputs u ε K F Γ t Y where
  mass := G.mass_of_weights hw u hδ hbudget
  band_pos := hc.band_pos
  length_pos := le_trans (by decide) hc.length
  length := G.length
  bins := G.card_labels
  period := le_rfl
  band_log := hc.log
  band_card := hc.band_card
  records a := hc.records (hrecord a)
  invariant a _ hp := G.W_prime (ofWeights hw) hp a
  fit := hf
  time := htime
  tol := ht
  precise := hprec
  threshold := hc.threshold
  scale := hc.scale
  cap := hc.cap
  fit_error := hc.fit_error ht hprec
  exposure_error := hc.exposure_error

/-- This implication is applied for each proposed suffix separately, before
the average over suffixes is used to fix the common band. -/
theorem candidate (hN : N ≤ K) (hδ : δ ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2)
    (hc : Combine.Costs P K B Γ ε)
    (hrecord : ∀ a, (K:ℝ)^5 * Real.log (Fintype.card (σ a)) ≤ P)
    (hf : Fit u F Y (t^2)) (htime : ∀ a, G.T a * P * 32 ≤ F)
    (ht : 0 ≤ t) (hprec : ((3*K).factorial : ℝ) * t ≤ ε)
    (he : R.meanBefore u Y ≤ e) : Combine.Candidate u ε N e := by
  have hp := G.top
  exact ⟨P, K, by omega, hN, Label s, Hidden (ofWeights hw) s,
    inferInstance, inferInstance, G.family (ofWeights hw), B, σ, inferInstance, R, F, Γ, t, Y,
    G.inputs hw R hδ hbudget hc hrecord hf htime ht hprec, he⟩

end Scale

end Chowla.Prefix
