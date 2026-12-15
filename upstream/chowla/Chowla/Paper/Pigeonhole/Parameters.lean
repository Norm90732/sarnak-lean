module

public import Chowla.Gram.Families
public import Chowla.Paper.Pigeonhole.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The common entropy and moment budget using the elementary dyadic estimate -/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Ladder Levels Gram
open Law (primes)

variable {W : Waves} {B : ℕ} {ξ ε : ℝ}

private lemma base_supply :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17*log H := by
  filter_upwards [Sieve.eventually_prime_count, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
    with H hc hh hl
  have hs : (primes H).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty,Nat.cast_zero,mul_zero] at hc
    exact (not_lt_of_ge hc) (by positivity)
  have hpos : 0 < (primes H).card := card_pos.mpr hs
  refine ⟨hs, ?_⟩
  have he : 2*(H:ℝ)/(primes H).card ≤ 16*log H := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold oldBound
  linarith

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem parameters (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10^8*ρ ≤ ε^2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B*H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10^8/(log H ^ A) ≤ ε^2 := by
  let ρ := ε^2 / 10^8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA,hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A,ρ,by unfold ρ; linarith,?_⟩
  filter_upwards [hmesh, eventually_log_power A, base_supply,
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (2176/ξ),
    log_atTop.eventually_ge_atTop (10^8/ε^2)] with H hn hh ho hl hlarge he'
  have hpos : 0 < log (H:ℝ) := zero_lt_one.trans_le hl
  have hR : 1 ≤ log (H:ℝ)^A := one_le_pow₀ hl
  refine ⟨⟨hR,hh,le_rfl,Nat.le_mul_of_pos_left H hB,hn.1,hn.2⟩,ho.1,?_,?_⟩
  · have h₁ : (2176:ℝ) ≤ log H * ξ := (div_le_iff₀ hξ).mp hlarge
    have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg (log H))
    have h₃ := mul_le_mul_of_nonneg_right ho.2 hpos.le
    have h₄ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hl hA) hξ.le
    linarith only [h₂,h₃,h₄]
  · have h₁ := he'.trans (le_self_pow₀ hl (show A ≠ 0 by omega))
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < ε^2)).mp h₁

end Chowla.Paper.Pigeonhole
