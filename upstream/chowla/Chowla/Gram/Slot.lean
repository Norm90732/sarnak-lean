module

public import Chowla.Gram.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniformly valid paired bands throughout the finite schedule -/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram
open Ladder Levels Levels.Band
open Law (primes mem_primes)

def first (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k*B) ((2^k*B)*H) ξ

def second (B H : ℕ) (ξ : ℝ) (k : ℕ) := band (2^k) ((2^k*B)*H) ξ

/-- All numerical conditions required of one matched pair. -/
structure Slot (B H : ℕ) (ξ R : ℝ) (L k : ℕ) : Prop where
  kpos : 0 < k
  base : 2 ≤ 2^k
  large : log H ^ L ≤ (↑(2^k:ℕ):ℝ)
  small : (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  below : 2*(2^k*B) ≤ H
  above : 3*R^9 ≤ (↑(2^k:ℕ):ℝ)
  slope : log (↑(2^k*B):ℝ) ≤ 2*k
  dense : Dense (first B H ξ k) (2^k*B) ξ
  dense' : Dense (second B H ξ k) (2^k) ξ
  count : (↑(2^k*B):ℝ) ≤ 8 * log (↑(2^k*B):ℝ) * (primes (2^k*B)).card

variable {B H k L J : ℕ} {ξ R : ℝ}

private lemma slot_log (hB : 0 < B) (hk : B ≤ k) :
    log (↑(2^k*B):ℝ) ≤ 2*k := by
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) (by positivity),
    Real.log_pow]
  have ht : log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) k),
    Real.log_le_self (Nat.cast_nonneg (α:=ℝ) B), Nat.cast_le (α:=ℝ) |>.mpr hk]

private lemma slot_cost (hB : 0 < B) (hH : 0 < H) (hu : 2^k*B ≤ H)
    (hξ : 0 < ξ) (hlog : 128/ξ ≤ log H)
    (hl : log H ^ 2 ≤ (↑(2^k:ℕ):ℝ)) :
    64*log (↑((2^k*B)*H):ℝ) ≤ (↑(2^k:ℕ):ℝ)*ξ := by
  have h₁ := Real.log_le_log (by positivity : 0 < (↑(2^k*B):ℝ)) (Nat.cast_le.mpr hu)
  rw [Nat.cast_mul _ H,Real.log_mul (by positivity) (by positivity)]
  have h₂ := (div_le_iff₀ hξ).mp hlog
  have h₃ := mul_le_mul_of_nonneg_right h₂ (Real.log_nonneg (by exact_mod_cast hH : (1:ℝ) ≤ H))
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_right hl hξ.le]

theorem eventually_slots (hθ : Theta) (hB : 0 < B) (hξ : 0 < ξ) (hξ' : ξ ≤ 1)
    (J L A : ℕ) : ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, Slot B H ξ (log H ^ A) L k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_strip hθ hξ hξ').and (dyadic_lower hθ))
  filter_upwards [firstSlot_atTop.eventually_ge_atTop B,slot_power_lower L,
    slot_power_lower 1,slot_power_lower 2, slot_power_lower (A*9+1), slot_power_upper hB J,
    log_atTop.eventually_ge_atTop 3, log_atTop.eventually_ge_atTop (128/ξ),
    log_atTop.eventually_ge_atTop N,eventually_gt_atTop 0] with
    H hJ hL h₁ h₂ hA hub hlog ht hn hH
  intro k hk
  have he := (mem_Ico.mp hk).1
  have hBk : B ≤ k := hJ.trans he
  have hkp : 0 < k := hB.trans_le hBk
  have hp : 2 ≤ 2^k := le_self_pow₀ (by decide) hkp.ne'
  have hx : N ≤ 2^k := by
    have hh := hn.trans (by simpa only [pow_one] using h₁ k he : log H ≤ (↑(2^k:ℕ):ℝ))
    exact_mod_cast hh
  have hx' : 2^k ≤ 2^k*B := Nat.le_mul_of_pos_right _ hB
  have hu : 2*(2^k*B) ≤ H := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1:ℝ) ≤ H)
      (by norm_num : (1/100:ℝ) ≤ 1)
    rw [Real.rpow_one] at hh
    exact_mod_cast (hub k hk).trans hh
  have hv := slot_cost hB hH (by omega : 2^k*B ≤ H) hξ ht (h₂ k he)
  have hv' := hv.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx') hξ.le)
  obtain ⟨hc,hd⟩ := hN _ (hx.trans hx')
  obtain ⟨hc',_⟩ := hN _ hx
  refine ⟨hkp,hp,hL k he,hub k hk,hu,?_,slot_log hB hBk,
    ⟨hp.trans hx',hξ,band_subset ..,band_count (by positivity) (by positivity) hc hv'⟩,
    ⟨hp,hξ,band_subset ..,band_count (by positivity) (by positivity) hc' hv⟩,hd⟩
  apply le_trans _ (hA k he)
  rw [pow_succ' (log (H:ℝ)) (A*9),pow_mul]
  have hpos : 0 < log (H:ℝ) := by linarith
  exact mul_le_mul_of_nonneg_right hlog (by positivity)

end Chowla.Gram
