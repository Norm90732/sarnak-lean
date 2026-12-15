module

public import Chowla.Ladder.Spacing
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Selecting the integer block lengths

In the backward construction we take the integer target
(log₂ T rounded down)^15. The actual aligned lengths, constructed
forwards, lie in the upper half of each target interval.
-/

@[expose] public section
noncomputable section

open Filter

namespace Chowla.Ladder

/-- Integer spacing inequalities for an actual change H → 2^ℓ H. -/
structure Gap (H ℓ : ℕ) : Prop where
  lower : H ≤ (2*ℓ)^15
  upper : ℓ^15 ≤ 2*H

theorem Gap.bounds {H ℓ : ℕ} (g : Gap H ℓ) :
    (H:ℝ)^(1/15:ℝ)/2 ≤ ℓ ∧ (ℓ:ℝ) ≤ 3*(H:ℝ)^(1/15:ℝ) := by
  have hpow (x : ℝ) (hx : 0 ≤ x) : (x^15)^(1/15:ℝ) = x := by
    rw [← Real.rpow_natCast_mul hx]
    norm_num
  constructor
  · have hh : (H:ℝ) ≤ (2*(ℓ:ℝ))^15 := by exact_mod_cast g.lower
    have hle := Real.rpow_le_rpow (Nat.cast_nonneg _) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity)] at hle
    linarith
  · have hh : (ℓ:ℝ)^15 ≤ 2*(H:ℝ) := by exact_mod_cast g.upper
    have hle := Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 1/15)
    rw [hpow _ (by positivity),Real.mul_rpow (by norm_num) (Nat.cast_nonneg H)] at hle
    have ht : (2:ℝ)^(1/15:ℝ) ≤ 3 := by
      refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/15:ℝ) ≤ 1)) ?_
      norm_num
    exact hle.trans (mul_le_mul_of_nonneg_right ht (by positivity))

inductive Route (H₀ : ℕ) : ℕ → Prop
  | start : Route H₀ H₀
  | extend {H ℓ : ℕ} (before : Route H₀ H) (gap : Gap H ℓ) : Route H₀ (2^ℓ*H)

theorem Route.mono {H₀ H : ℕ} (r : Route H₀ H) : H₀ ≤ H := by
  induction r with
  | start => exact le_rfl
  | extend r g ih => exact ih.trans (Nat.le_mul_of_pos_left _ (by positivity))

theorem large_log_power :
    ∀ᶠ q : ℕ in atTop, 4*q^30 ≤ 2^q := by
  have ho := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 30
    (by norm_num : (1:ℝ) < 2)).def (by norm_num : (0:ℝ) < 1/4)
  filter_upwards [ho] with q h
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℝ)) 30),
    abs_of_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) _)] at h
  have hh : (4:ℝ)*q^30 ≤ 2^q := by linarith
  exact_mod_cast hh

private theorem last_step {q H T : ℕ} (hq : q = Nat.log 2 T)
    (hT : 0 < T) (hH : 0 < H)
    (hsmall : 4*q^30 ≤ 2^q) (hh : H ≤ q^15) (hh' : q^15 < 2*H) :
    ∃ ℓ : ℕ, Gap H ℓ ∧ 2^ℓ*H ≤ T ∧ T < 2*(2^ℓ*H) := by
  have hp : 2^q ≤ T := by rw [hq]; exact Nat.pow_log_le_self 2 hT.ne'
  have hm : 4*H^2 ≤ T := by
    have hq' : H^2 ≤ q^30 := by
      simpa only [← pow_mul] using Nat.pow_le_pow_left hh 2
    exact (Nat.mul_le_mul_left 4 hq').trans (hsmall.trans hp)
  have hle : H ≤ T := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) H]
  let ℓ := Nat.log 2 (T/H)
  have hpos := Nat.div_pos hle hH
  have hu : 2^ℓ * H ≤ T :=
    (Nat.le_div_iff_mul_le hH).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hl : T < 2 * (2^ℓ * H) := by
    have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (T/H)
    convert (Nat.div_lt_iff_lt_mul hH).mp ht using 1
    dsimp [ℓ]
    ring
  have hℓ : ℓ ≤ q := by
    rw [hq]
    exact Nat.log_mono_right (Nat.div_le_self T H)
  have hqℓ : q < 2*ℓ := by
    have hpow : T < 2^(2*ℓ) := by
      apply lt_of_mul_lt_mul_right _ (Nat.zero_le T)
      calc
        _ = T^2 := by ring
        _ < (2*(2^ℓ*H))^2 := Nat.pow_lt_pow_left hl (by decide)
        _ = 2^(2*ℓ) * (4*H^2) := by rw [mul_comm 2 ℓ,pow_mul]; ring
        _ ≤ _ := Nat.mul_le_mul_left _ hm
    rw [hq]
    exact Nat.log_lt_of_lt_pow hT.ne' hpow
  exact ⟨ℓ,⟨hh.trans (Nat.pow_le_pow_left hqℓ.le 15),
    (Nat.pow_le_pow_left hℓ 15).trans hh'.le⟩,hu,hl⟩

/-- Every sufficiently large target admits an actual finite sequence
starting below the original input length. The lower cutoff A is arbitrary
and stays independent of the number of steps. -/
theorem route_to_target {A h : ℕ} (ha : 1 ≤ A) (hh : 2^A ≤ h)
    (hg : ∀ q ≥ A, 4*q^30 ≤ 2^q) (T : ℕ) (ht : A ≤ T) :
    ∃ H₀ H : ℕ, A ≤ H₀ ∧ H₀ ≤ h ∧ Route H₀ H ∧ H ≤ T ∧ T < 2*H := by
  induction T using Nat.strong_induction_on with
  | h T ih =>
    by_cases hle : T ≤ h
    · exact ⟨T,T,ht,hle,.start,le_rfl,by omega⟩
    let q := Nat.log 2 T
    have hq : A ≤ q := Nat.le_log_of_pow_le (by decide) (hh.trans (by omega))
    have hq' : 0 < q := by omega
    have hsmall := hg q hq
    have hT : 0 < T := by omega
    have ht' : A ≤ q^15 := hq.trans (Nat.le_self_pow (by decide) _)
    have hprev : q^15 < T := by
      have hp : 2^q ≤ T := Nat.pow_log_le_self 2 hT.ne'
      have hval : q^15 ≤ q^30 := Nat.pow_le_pow_right hq' (by decide)
      omega
    obtain ⟨H₀,H,h₁,h₂,r,h₃,h₄⟩ := ih _ hprev ht'
    have hH := ha.trans (h₁.trans r.mono)
    obtain ⟨ℓ,g,hu,hl⟩ := last_step rfl hT hH hsmall h₃ h₄
    exact ⟨H₀,2^ℓ*H,h₁,h₂,.extend r g,hu,hl⟩

end Chowla.Ladder
