module

public import Chowla.Ascent.Remove
public import Chowla.Ascent.RMS
public import Chowla.Ascent.Segment
public import Chowla.Sample.Closure
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # A valid code at an intermediate stage -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

/-- Deterministic fields for a fixed choice of bins up to a stage. -/
structure State where
  H : ℕ
  T : ℕ
  w : Weight
  a : Code H

namespace State

def error (z : State) (u : Cut) := risk u (128*z.T) z.w.W z.a

theorem error_nonneg (z : State) (u : Cut) : 0 ≤ z.error u :=
  risk_nonneg u _ z.w.bdd z.w.nonneg z.a

/-- The bounds needed to apply another stage of the numerical schedule. -/
structure Valid (z : State) (Q : ℕ) (B₀ : ℝ) (j : ℕ) : Prop where
  pos : 0 < z.T
  time : z.T ≤ z.H
  low : Q^(2^j) ≤ z.H
  high : (z.H : ℝ) ≤ X Q (j*k Q)
  period : Real.log z.w.M ≤ X Q (j*k Q)
  primes : ∀ p : ℕ, p.Prime → p ∣ z.w.M → (p:ℝ) ≤ X Q (j*k Q)
  cap : ∀ n, z.w.W n ≤ B Q B₀ j
  cost : z.a.cost ≤ z.H * rho Q j / B Q B₀ j

variable {Q j : ℕ} {B₀ : ℝ} {z : State} (s : Bins.Supply Q)

/-- Deterministic transformation of lengths and weights at one stage. -/
structure Advances (z z' : State) (j : ℕ) (x : Label (s.stage j)) : Prop where
  height : z'.H = s.D j x * z.H
  time : z'.T = s.D j x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.stage j) x) n

theorem small_primes (hz : z.Valid Q B₀ j) (x : Label (s.stage j))
    (p : ℕ) (hp : p.Prime) (h : p ∣ z.w.M * Fixed.q (chosen (s.stage j) x)) :
    (p:ℝ) ≤ X Q ((j+1)*k Q) := by
  rcases hp.dvd_mul.mp h with h | h
  · exact (hz.primes p hp h).trans
      (X_mono Q (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  by_contra hn
  refine (hp.coprime_iff_not_dvd.mp ?_) h
  refine Nat.Coprime.prod_right (fun i _ => Nat.Coprime.prod_right (fun r hr =>
    (Nat.coprime_primes hp (((s.stage j i).bin (x i)).hp r hr)).mpr ?_))
  intro he
  subst r
  exact hn (s.stage_upper j p (mem_biUnion.mpr
    ⟨i, mem_univ i, (s.stage j i).bin_subset (x i) hr⟩)).le

theorem low_next (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    Q^(2^(j+1)) ≤ s.D j x * z.H := by
  rw [pow_succ, pow_mul, sq]
  exact Nat.mul_le_mul (hz.low.trans (s.stage_H_le_D j x hz.high)) hz.low

def toll (Q j : ℕ) : ℝ :=
  2 * √(beta Q) + √(√(8 * (Sample.Schedule.L Q * beta Q * rho Q j * R Q j / theta Q j)))

def extraToll (Q j : ℕ) : ℝ :=
  2 * √(√(Real.exp (8 * k Q / v Q (j * k Q)) - 1))

theorem toll_nonneg (Q j : ℕ) : 0 ≤ toll Q j := by unfold toll; positivity
theorem extraToll_nonneg (Q j : ℕ) : 0 ≤ extraToll Q j := by unfold extraToll; positivity

theorem next_one (u : Cut) (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hj : j < m Q) (hz : z.Valid Q B₀ j) (x : Label (s.stage j)) :
    ∃ z' : State, z'.Valid Q B₀ (j+1) ∧ Advances s z z' j x ∧
      √(z'.error u) ≤ Sample.Schedule.L Q *
        √(risk u (128*z.T) (fun n => z.w.W n * Fixed.A (chosen (s.stage j) x) n) z.a)
        + toll Q j := by
  let b := chosen (s.stage j) x
  let D := s.D j x
  have hs : Fixed.Separate b := (s.stage_separate j).fixed x
  have hc : (Fixed.q b).Coprime z.w.M := (s.stage_coprime j hz.primes).coprime_dvd_left
    (StageBins.chosen_q_dvd (s.stage j) x)
  have hp (p : ℕ) (h : p ∈ Fixed.S b) : z.H ≤ p := by
    exact_mod_cast hz.high.trans (s.stage_lower j p
      (StageBins.subset (s.stage j) x h)).le
  have ht : 0 < 128*z.T := Nat.mul_pos (by decide) hz.pos
  have hB := B_pos Q (zero_lt_one.trans_le hb) j
  obtain ⟨a, ha, he⟩ := fixed_step u z.w b z.a hs hc hp ht (hz.pos.trans_le hz.time)
    (s.stage_D_pos j x) rfl (s.stage_D_le j x)
    (zero_le_one.trans (L_ge_one Q)) (s.stage_d_le j x) hB hz.cap
    (rho_pos Q j).le (theta_pos Q j) hz.cost (s.stage_cap j hj x)
  let z' : State := ⟨D*z.H, D*z.T, z.w.extend hs hc, a⟩
  refine ⟨z', ?_, ⟨rfl, rfl, fun _ => rfl⟩, ?_⟩
  · refine ⟨Nat.mul_pos (s.stage_D_pos j x) hz.pos,
      Nat.mul_le_mul_left _ hz.time, low_next s hz x, s.stage_H j x hz.high,
      s.stage_log j x z.w.pos hz.period, small_primes s hz x,
      z.w.extend_bound hs hc hz.cap (s.stage_cap j hj x),
      ha.trans ?_⟩
    exact hQ.closure hb hb' hj rfl hz.low (s.stage_period j x z.w.pos hz.period)
  · rw [show ⌊Fixed.X (chosen (s.stage j) x)⌋₊ * (128*z.T) = 128*(D*z.T)
      from Nat.mul_left_comm _ _ _, Fintype.card_fin, add_assoc] at he
    exact he

end State
end Chowla.Ascent
