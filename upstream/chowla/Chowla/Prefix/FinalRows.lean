module

public import Chowla.Prefix.Assembly
public import Chowla.Ascent.Interface
public import Chowla.Sample.Suffix
import Mathlib.Tactic.Linarith

/-! # The fitted messages obtained from the two ascent dictionaries

All count and decoder bounds are discharged using the deterministic
schedule. The only remaining estimate is the mean of the two risks
with the appropriate weights.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

/-- Slots of the suffix. -/
abbrev later (s : Bins.Supply Q) := s.segment (h Q) (m Q - h Q)

/-- The candidate cost at one suffix label after averaging all prefixes. -/
def postCost (ξ : ℝ) (Y : Obs) (j : Ascent.Post s) : ℝ :=
  ∑ b, prior (slots s) b * Row.price cut (Ascent.T s b) (Ascent.P s j) (chosen (later s) j)
    (Ascent.old s x.A x.U x.V b) (x.lower b) (x.upper j b) ξ Y

theorem cutoff_band (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    cutoff Q ^ 6 ≤ Ascent.P s j :=
  (Nat.pow_le_pow_right (show 0 < cutoff Q from
    (show 0 < 200 by decide).trans_le (cutoff_large hQ.ranges)) (show 6 ≤ 9 by decide)).trans
    (hQ.suffix_band s j).large

theorem suffix_large (hQ : Large Q) (s : Bins.Supply Q) (j : Ascent.Post s) :
    ∀ p ∈ Fixed.S (chosen (later s) j), 3 * cutoff Q < p := by
  intro p hp
  have hk := cutoff_large hQ.ranges
  refine lt_trans ?_ ((hQ.suffix_band s j).lower p hp)
  have h : 3*cutoff Q < cutoff Q^2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact h.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

/-- The fit limit is taken after both code families have been produced. -/
theorem Ready.messages (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (j : Ascent.Post s) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      (scale a.large s (cutoff_band a.large s j)).Messages x.seed cut
        (B Q (x.V / Divisors.mass x.A) (h Q)) (postCost x ξ Y j) Y := by
  let P := Ascent.P s j
  let G := scale a.large s (cutoff_band a.large s j)
  let M := (2*P).factorial
  have : NeZero M := ⟨(Nat.factorial_pos _).ne'⟩
  have hX := a.large.suffix_max s j
  have hg := a.large.suffix_band s j
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j) hX
  have l := fun b => a.setting s (cutoff_band a.large s j) hX x.seed b
    (M := M) (dvd_refl _) (chosen (later s) j) ((a.large.suffix_separate s).fixed j)
    hg.d_lower (a.large.suffix_d s j) (suffix_large a.large s j) hg.upper
    (a.large.suffix_cap s j) (a.large.radius_log (Nat.cast_pos.mpr hc.band_pos) hX) hK
  exact G.messages_eventually x.seed x.lower (x.upper j) hg hc.length hc.log l
    (a.large.rate x.seed.capLo hξ hξ')
    (fun b => a.large.pair_cost x.seed.capLo x.seed.capHi hs (x.length b)
      (x.lower b).card_pos (x.lower_cost b))
    (fun b => a.large.upper_cost x.seed.capLo (G.length b) (Nat.floor_le (X_pos ..).le)
      (x.upper j b).card_pos (x.upper_cost j b))

include a in
theorem Ready.select_books (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3)
    (he : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∑ j, prior (later s) j * postCost x ξ Y j ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  refine a.select hε s x.seed hδ (prior (later s)) (StageBins.prior_nonneg _)
    (StageBins.prior_sum _) (Ascent.P s) (cutoff_band a.large s) (a.large.suffix_max s) ?_
  have hall := Filter.eventually_all.mpr (a.messages x hξ hξ' hK hs)
  exact (hall.and he).mono fun Y h => ⟨postCost x ξ Y, h.1, h.2⟩


end Scheduled

end Chowla.Prefix
