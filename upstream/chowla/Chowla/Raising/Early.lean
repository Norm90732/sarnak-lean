module

public import Chowla.Raising.Uniform
public import Chowla.Ladder.Removal

/-! # Supplying the raising input at the earlier lengths

The polynomial dictionaries suffice for both the four removal estimates
and the ascent. The sole prime-count input is the same theta estimate
used by the selection argument.
-/

@[expose] public section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (Small width z goal threshold triple)

variable {W : Waves} {c Z ξ η δ : ℝ} {B H k : ℕ} {P : Finset ℕ}

theorem WaveNets.nets (hn : WaveNets W) : Ladder.Nets W := by
  obtain ⟨C,hC,hcov⟩ := hn.cover
  refine ⟨1+4*C,by positivity,?_⟩
  filter_upwards [hcov,eventually_ge_atTop 4] with m h hm
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  have hl := Real.log_le_log (by norm_num) hm'
  rw [one_div]
  refine Gram.loose_of_atom hn.relative h (by positivity) ?_
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith [mul_le_mul_of_nonneg_left hl hC]

/-- Conditions shared by the two choices of narrow prime bands. -/
structure Ready (H : ℕ) (δ : ℝ) : Prop where
  pos : 0 < H
  small : Small δ
  large : 100 ≤ scale H
  height : 100 ≤ z δ
  cost : exp (z δ) ≤ scale H

theorem ready_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Ready H (threshold c H) := by
  filter_upwards [Ladder.usable_eventually hc hc', Ladder.room_eventually,
    scale_tendsto.eventually_ge_atTop 100,
    Ladder.log_smaller 1 (by norm_num) (by norm_num : (0:ℝ) < 1/100)]
    with H hu hr hs hl
  refine ⟨hu.pos,hu.ready.small,hs,?_,?_⟩
  · unfold z
    linarith [hu.ready.small.inv_sq_large (m := 100) (by decide)]
  · rw [Ladder.threshold_z c (by linarith [hr.third])]
    have hh : (triple H)^c ≤ triple H := by
      simpa using Real.rpow_le_rpow_of_exponent_le hr.third hc'.le
    have he : exp (triple H) = Ladder.R H := Real.exp_log (zero_lt_one.trans_le hr.loglog)
    exact (Real.exp_le_exp.mpr hh).trans (he.trans_le (hr.loglog_le.trans (by
      simpa [scale] using hl)))

namespace Ready

variable (h : Ready H δ)
include h

lemma log_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) : scale H ≤ log B :=
  (le_self_pow₀ (show 1 ≤ scale H by linarith [h.large]) (by decide : 5 ≠ 0)).trans
    ((scale_fifth H).trans_le hl)

lemma width_lower (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) :
    100 / (log B)^2 ≤ exp (-z δ) := by
  have hg := h.log_lower hl
  have hp : 0 < log B := by linarith [h.large]
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (by positivity) (Real.exp_pos _),
    one_mul, sq]
  exact mul_le_mul (h.large.trans hg) (h.cost.trans hg) (Real.exp_pos _).le hp.le

/-- The prime set may occupy any smaller subinterval at the lower
endpoint, as long as the log-width is at least exp(-z). -/
theorem of_band (hZ : 0 < Z) (hB : 0 < B) (he : Even B)
    (hl : (H:ℝ)^(1/20:ℝ) ≤ log B) (hu : log B ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (B:ℝ) ≤ Real.sqrt (log Z))
    (hη : exp (-z δ) ≤ η) (hξ : η ≤ ξ) (hξ' : ξ ≤ 1)
    (ht : Ladder.CountAt B)
    (hprime : ∀ p ∈ P, Nat.Prime p)
    (hr : ∀ p ∈ P, (B:ℝ) ≤ p ∧ (p:ℝ) ≤ B*(2:ℝ)^ξ)
    (hf : ∀ p : ℕ, Nat.Prime p → (B:ℝ) < p → (p:ℝ) < B*(2:ℝ)^η → p ∈ P) :
    Large H B P Z ξ (z δ) := by
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  refine ⟨h.pos,hB,h.large,h.height,h.cost,hl,hu,hη.trans hξ,hξ',hZ,hfit,hprime,
    ?_,fun p hp => (hr p hp).2,?_⟩
  · intro p hp
    have hle : B ≤ p := by exact_mod_cast (hr p hp).1
    refine hle.lt_of_ne ?_
    intro hbp
    have hd : 2 ∣ p := hbp ▸ even_iff_two_dvd.mp he
    have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hprime p hp)).mp hd
    have hbig : (2:ℝ) < B := by
      linarith [h.log_lower hl,h.large,Real.log_le_sub_one_of_pos hb]
    have hbig' : 2 < B := by exact_mod_cast hbig
    omega
  · have hc := ht η P ((h.width_lower hl).trans hη) (hξ.trans hξ') hf
    calc
      _ = exp (z δ) * (B * exp (-z δ)) := by
        rw [mul_left_comm,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
      _ ≤ exp (z δ) * (B * η) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη hb.le) (Real.exp_pos _).le
      _ ≤ exp (z δ) * (32 * (P.card:ℝ) * log B) :=
        mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
      _ = _ := by ring

theorem dyadic (hZ : 0 < Z) (hn : Ladder.Narrow P k (width δ))
    (hf : Ladder.Full P k (width δ)) (hl : (H:ℝ)^(1/20:ℝ) ≤ log ((2:ℝ)^k))
    (hu : log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ))
    (hfit : (2:ℝ)^k ≤ Real.sqrt (log Z)) (ht : Ladder.CountAt ((2:ℝ)^k)) :
    Large H (2^k) P Z (width δ) (z δ) := by
  have hk : k ≠ 0 := by
    rintro rfl
    rw [pow_zero,Real.log_one] at hl
    have hp := h.pos
    exact (by positivity : 0 < (H:ℝ)^(1/20:ℝ)).not_ge hl
  have hw : exp (-z δ) ≤ goal δ := Real.exp_le_exp.mpr (by linarith [h.height])
  refine h.of_band hZ (by positivity) (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk)
    (by push_cast; exact hl) (by push_cast; exact hu) (by push_cast; exact hfit)
    (hw.trans h.small.goal_le_width) le_rfl h.small.width_one (by push_cast; exact ht)
    hn.prime ?_ ?_
  · intro p hp
    push_cast
    exact ⟨(hn.range p hp).1,(hn.range p hp).2.le⟩
  · push_cast
    exact fun p hp hlo hhi => hf p hp hlo.le hhi

end Ready

/-- Supply the input to the early length iteration in §A.6. -/
theorem WaveNets.earlyRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hθ : Ladder.Theta) (hc : 0 < c) (hc' : c < 1) : Ladder.EarlyRaising W c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp hθ.count
  filter_upwards [hn.raised ha 0,ready_eventually hc hc',
    scale_tendsto.eventually_ge_atTop M] with H h hr hH
  intro Z hz _ _ _ k P _ hP hf hl hu hfit _ _
  have hB : M ≤ (2:ℝ)^k := by
    have hl' : (H:ℝ)^(1/20:ℝ) ≤ log ((↑(2^k:ℕ)):ℝ) := by push_cast; exact hl
    have hm := hH.trans (hr.log_lower hl')
    push_cast at hm
    exact hm.trans (Real.log_le_self (by positivity))
  have hg := hr.dyadic (zero_lt_one.trans hz) hP hf hl hu hfit (hM _ hB)
  intros r K a
  have hrise := @h (2^k) P Z _ hg 0 le_rfl r K a
  simpa only [pow_zero,mul_one,one_mul,zero_add,pow_one,Nat.cast_pow,Nat.cast_ofNat,
    mul_comm Z,mul_comm H] using hrise

end Chowla.Raise

