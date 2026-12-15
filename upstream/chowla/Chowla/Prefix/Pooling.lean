module

public import Chowla.Prefix.FinalRows
public import Chowla.Rows.Prices
public import Chowla.Sample.LastVariance
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Factorial

/-! # Pooling on one period for every suffix

The period below is used for integration only. In particular, no residue
from the other suffixes occurs in the stored word at a selected suffix.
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

theorem suffix_coprime (hQ : Large Q) (s : Bins.Supply Q) :
    (3 * cutoff Q).factorial.Coprime (StageBins.q (later s)) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun l _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let j' : Ascent.Post s := Function.update j i l
  have hmem : p ∈ (chosen (later s) j' i).S := by
    have he : j' i = l := Function.update_self _ _ _
    rw [chosen, he]
    exact hp
  have hn := suffix_large hQ s j' p (mem_biUnion.mpr ⟨i,mem_univ i,hmem⟩)
  exact ((((later s i).bin l).hp p hp).coprime_factorial_of_lt hn).symm

/-- There is a common multiple of the old modulus, all suffix moduli and
all the prime bands. Sharing this multiple does not require the bands
for different suffixes to be disjoint. -/
theorem common_period (s : Bins.Supply Q) :
    ∃ M : ℕ, 0 < M ∧ (3*cutoff Q).factorial ∣ M ∧ StageBins.q (later s) ∣ M ∧
    ∀ j, ∀ p ∈ primes (Ascent.P s j), p ∣ M := by
  let D := (3*cutoff Q).factorial * StageBins.q (later s)
  let F := fun j => (2 * Ascent.P s j).factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (StageBins.q_pos _)
  refine ⟨D * ∏ j, F j, Nat.mul_pos hd (prod_pos (fun j _ => Nat.factorial_pos _)),
    (dvd_mul_right _ _).trans (dvd_mul_right D _),
    (dvd_mul_left _ _).trans (dvd_mul_right D _), ?_⟩
  intro j p hp
  have hf : p ∣ F j :=
    Nat.dvd_factorial (mem_primes.mp hp).2.pos (mem_primes.mp hp).1.2.le
  exact (hf.trans (dvd_prod_of_mem F (mem_univ _))).trans (dvd_mul_left _ D)

include a x in
theorem Ready.band_ne (j : Ascent.Post s) : (primes (Ascent.P s j)).Nonempty := by
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j)
    (a.large.suffix_max s j)
  have hk : 0 < cutoff Q := (show 0 < 200 by decide).trans_le hc.length
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hc.band_card))

include a in
theorem Ready.pool_prefix (hξ : 0 < ξ) (hu : 1 / u Q ≤ ξ^2)
    {Y : Obs} (hy : UnitBound Y) (b : Ascent.Pre s) :
    (∑ j, prior (later s) j * Ascent.err cut (128*Ascent.T s b) Y
      (Rows.lowerW (chosen (later s) j) (Ascent.old s x.A x.U x.V b) (Ascent.P s j))
      (x.lower b)) ≤
    4 * Ascent.err cut (128*Ascent.T s b) Y (Ascent.old s x.A x.U x.V b) (x.lower b) +
      12 * ξ := by
  obtain ⟨M,hM,hm,hq,hd⟩ := common_period s
  have : NeZero M := ⟨hM.ne'⟩
  have hc (j) (p) (hp : p ∈ primes (Ascent.P s j)) : (3*cutoff Q).factorial.Coprime p :=
    ((mem_primes.mp hp).2.coprime_factorial_of_lt
      ((top a.large.ranges (cutoff_band a.large s j)).trans_le (mem_primes.mp hp).1.1)).symm
  have htop := a.large.suffix_variance s hd (a.band_ne x)
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let G := scale a.large s (cutoff_band a.large s j)
  have ht : 0 < 128 * Ascent.T s b := Nat.mul_pos (by decide) (G.time_pos b)
  have hh : 0 < Ascent.H s b := (G.time_pos b).trans_le (G.time_le b)
  have h := Rows.pooled_lower cut (Ascent.P s) (a.large.suffix_separate s) hm hq
    (suffix_coprime a.large s) (G.W_period (ofWeights x.seed) b)
    ((G.family (ofWeights x.seed)).W_nonneg b) (G.W_mean_le (ofWeights x.seed) hm b)
    hd hc (a.large.suffix_error s) htop hy ht hh (x.lower b)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff).mpr ⟨hξ.le,hu⟩) (by norm_num)))

include a x in
theorem Ready.books_candidate {τ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hu : 1 / u Q ≤ ξ^2) (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (hτ : 0 < τ)
    (he : 250000 * (128 * (4 * ((e Q δ (h Q))^2 + τ) + 12*ξ) +
      128 * ((e Q δ (m Q))^2 + τ) + ξ) ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  apply a.select_books x hε hδ hξ hξ' hK hs
  filter_upwards [Ascent.eventually_unit cut, x.lower_err τ hτ, x.upper_err τ hτ]
    with Y hy hl hr
  exact (Rows.pooled_prices x Y ξ (a.pool_prefix x hξ hu hy) hl hr).trans he


end Scheduled

end Chowla.Prefix
