module

public import Chowla.Gram.Grid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # The common entropy and moment scale at two fixed-ratio lengths -/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels
open Law (primes)

variable {W : Waves} {B H h A : ℕ} {ξ ε ρ : ℝ}

lemma old_supply (hθ : Theta) :
    ∀ᶠ H : ℕ in atTop, (primes H).Nonempty ∧ oldBound H ≤ 17*log H := by
  filter_upwards [dyadic_lower hθ, eventually_gt_atTop 0, log_atTop.eventually_ge_atTop 1]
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

lemma eventually_log_power (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, 3 * (log H ^ A)^9 ≤ H := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := A*9)).def
    (show (0:ℝ) < 1/3 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs,log_atTop.eventually_ge_atTop 0]
    with H ht hl
  change ‖log (H:ℝ)^(A*9)‖ ≤ 1/3 * ‖(H:ℝ)‖ at ht
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),pow_mul] at ht
  linarith only [ht]

private lemma compare_mesh (hH : 1 ≤ log (H:ℝ)) (h₂ : 0 < h)
    (hu : h ≤ H^2) (hl : log 4 + 2*(2:ℝ)^A ≤ log H) :
    log 4 + 2*log h ^ A ≤ log H ^ (A+3) := by
  have hb : log (h:ℝ) ≤ 2*log H := by
    have ht := Real.log_le_log (by positivity : 0 < (h:ℝ))
      (by exact_mod_cast hu : (h:ℝ) ≤ (H:ℝ)^2)
    simpa using ht
  have hn : 0 ≤ log (h:ℝ) := Real.log_nonneg (by exact_mod_cast h₂)
  have he := pow_le_pow_left₀ hn hb A
  rw [mul_pow] at he
  have hlog : 0 ≤ log 4 := Real.log_nonneg (by norm_num)
  calc
    _ ≤ (log 4 + 2*(2:ℝ)^A) * log H ^ A := by
      linarith only [he,le_mul_of_one_le_right hlog (one_le_pow₀ hH (n := A))]
    _ ≤ log H * log H ^ A := mul_le_mul_of_nonneg_right hl (by positivity)
    _ ≤ _ := by
      rw [← pow_succ']
      exact pow_le_pow_right₀ hH (by omega)

lemma eventually_loose (hnet : PolyNet W) (hρ : 0 < ρ) (hB : 0 < B) :
    ∃ A : ℕ, 3 ≤ A ∧ ∀ᶠ H : ℕ in atTop,
      LooseNet W (3*H) (log H ^ A) ρ ∧ LooseNet W (3*(B*H)) (log H ^ A) ρ := by
  obtain ⟨M,hM⟩ := hnet.cover ρ hρ
  obtain ⟨N,hN⟩ := eventually_atTop.mp hM
  refine ⟨M+3,by omega,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0,eventually_ge_atTop (3*B),
    log_atTop.eventually_ge_atTop 1,log_atTop.eventually_ge_atTop (log 4+2*(2:ℝ)^M)]
    with H hn hh hb hl hd
  have h (k : ℕ) (hk : H ≤ k) (hk' : k ≤ H^2) :
      LooseNet W k (log H^(M+3)) ρ :=
    loose_of_atom hnet.relative (hN _ (hn.trans hk)) hρ.le
      (compare_mesh hl (hh.trans_le hk) hk' hd)
  have h₁ : 3*H ≤ 3*(B*H) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hB)
  have h₂ : 3*(B*H) ≤ H^2 := by rw [← mul_assoc,sq]; exact Nat.mul_le_mul_right H hb
  exact ⟨h _ (by omega) (h₁.trans h₂), h _ (by omega) h₂⟩

/-- A single exponent A suffices for both nets and the moment allowance.
The mesh is fixed at a value dictated by the requested removal error. -/
theorem eventually_parameters (hθ : Theta) (hnet : PolyNet W) (hB : 0 < B)
    (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ (A : ℕ) (ρ : ℝ), 10^8*ρ ≤ ε^2 ∧
      ∀ᶠ H : ℕ in atTop, WeightedWindows W H H (B*H) (log H ^ A) ρ ∧
        (primes H).Nonempty ∧ 128 * oldBound H * log H ≤ log H ^ A * ξ ∧
        10^8/(log H ^ A) ≤ ε^2 := by
  let ρ := ε^2 / 10^8
  have hρ : 0 < ρ := by unfold ρ; positivity
  obtain ⟨A,hA,hmesh⟩ := eventually_loose hnet hρ hB
  refine ⟨A,ρ,by unfold ρ; linarith,?_⟩
  filter_upwards [hmesh, eventually_log_power A, old_supply hθ,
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

end Chowla.Gram
