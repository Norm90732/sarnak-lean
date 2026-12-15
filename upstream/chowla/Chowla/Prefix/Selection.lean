module

public import Chowla.Prefix.Setting

/-! # Selecting the suffix after the common refinement

The row estimates for different suffixes are allowed to depend on the fit.
Simultaneous refinement at finitely many precisions makes the entire averaged
estimate available before selecting a single prime band.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Scheduled

variable {Q N : ℕ} {A : Finset ℕ} {U V ε δ : ℝ} {cut : Cut}

/-- Extract one common suffix from a weighted mean bound which holds
eventually along the simultaneous refinement filter. -/
theorem Ready.select (a : Ready N Q ε) (hε : 0 < ε)
    (s : Bins.Supply Q) (hw : Sample.SeedWeights A U V δ Q) (hδ : δ ≤ ε)
    {J : Type*} [Fintype J] (w : J → ℝ) (hw₀ : ∀ j, 0 ≤ w j) (h1 : ∑ j, w j = 1)
    (P : J → ℕ) (hp : ∀ j, cutoff Q ^ 6 ≤ P j) (hX : ∀ j, (P j:ℝ) ≤ X Q (n Q))
    (hr : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∃ e : J → ℝ,
      (∀ j, (scale a.large s (hp j)).Messages hw cut (B Q (V / Divisors.mass A) (h Q)) (e j) Y) ∧
      ∑ j, w j * e j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  let t := ε / ((3*cutoff Q).factorial : ℝ)
  have hm : (0:ℝ) < (3*cutoff Q).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht : 0 < t := div_pos hε hm
  have hprec : ((3*cutoff Q).factorial:ℝ)*t ≤ ε := (mul_div_cancel₀ _ hm.ne').le
  have hfit : ∀ᶠ Y in (Ascent.fits cut : Filter Obs), ∀ j, Fit cut (cutoff Q * P j * 32) Y (t^2) :=
    Filter.eventually_all.mpr fun j => Ascent.eventually_fit cut _ (pow_pos ht 2)
  obtain ⟨Y, hf, e, hrec, he⟩ := (hfit.and hr).exists
  refine Combine.Candidate.select w e hw₀ h1 ?_ he
  intro j
  obtain ⟨σ,hσ,R,hrecord,herr⟩ := hrec j
  let G := scale a.large s (hp j)
  have htime (b : Label (slots s)) : G.T b * P j * 32 ≤ cutoff Q * P j * 32 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ((G.time_le b).trans (G.length b)))
  exact G.candidate hw R a.start_le hδ (a.budget s)
    (a.comparison _ _ hw.capLo hw.capHi (hp j) (hX j)) hrecord (hf j) htime ht.le hprec herr


end Scheduled

end Chowla.Prefix
