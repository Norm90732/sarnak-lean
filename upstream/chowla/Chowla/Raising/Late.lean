module

public import Chowla.Raising.Early
public import Chowla.Ladder.Supply

/-! # The ascent at the terminal prime ranges

For each even lower endpoint in the fixed first range, the chosen primes
fill the strip of width δ^10/32. We apply the same count and ascent as
at the earlier dyadic endpoints. The actual radius increment is charged
at the full width δ^10.
-/

@[expose] public section
noncomputable section
open Filter
open Real (exp log)

namespace Chowla.Raise

open Levels
open Ladder (threshold z height R make narrow FixedBands)

variable {W : Waves} {a A D b c X Z δ : ℝ} {H i : ℕ}

/-- The loss of a factor 32 in the width is absorbed by the cost. -/
theorem Ready.final_width (h : Ready H δ) : exp (-z δ) ≤ δ^10/32 := by
  have hp := h.small.pos
  have hw : 32 ≤ (1/δ)^90 :=
    (show 32 ≤ 1/δ by linarith [h.small.inv_large]).trans
      (le_self_pow₀ h.small.inv_one (by decide : 90 ≠ 0))
  have hl : 32*(1/δ)^10 ≤ exp (z δ) := by
    calc
      _ ≤ (1/δ)^90 * (1/δ)^10 := mul_le_mul_of_nonneg_right hw (by positivity)
      _ = z δ := by rw [← pow_add]; rfl
      _ ≤ _ := by linarith [Real.add_one_le_exp (z δ)]
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hl
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num),one_mul,mul_comm]
  exact hl

/-- Compare log-endpoints of the final bands with the base length. -/
theorem final_range (ha : 0 < a) (hr : 2 ≤ R X) (hra : 2 / a^20 ≤ R X)
    (hh : H ≤ height X) (hh' : height X < 2*H) :
    (H:ℝ)^(1/20:ℝ) ≤ a * R X ∧ R X / 3 ≤ (H:ℝ)^(1/10:ℝ) := by
  have hp : 1 ≤ R X := by linarith
  have hrp : 0 < R X := by linarith
  have hr₁ : 2 ≤ a^20 * (R X)^8 := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hra.trans (le_self_pow₀ hp (by decide : 8 ≠ 0)))
  have hH : (H:ℝ) ≤ (a * R X)^20 := by
    calc
      _ ≤ 2 * (R X)^12 := (Nat.cast_le.mpr hh).trans (Ladder.height_upper hp)
      _ ≤ a^20 * (R X)^8 * (R X)^12 := mul_le_mul_of_nonneg_right hr₁ (by positivity)
      _ = _ := by ring
  have hh₂ : (height X:ℝ) < 2*H := by exact_mod_cast hh'
  have ht : (R X)^10 ≤ (H:ℝ) := by
    have h₁ : 2 ≤ (R X)^2 := hr.trans (le_self_pow₀ hp (by decide))
    have h₂ : 2*(R X)^10 ≤ (height X:ℝ) := by
      calc
        _ ≤ (R X)^2*(R X)^10 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = (R X)^12 := by ring
        _ ≤ _ := Nat.le_ceil _
    linarith
  constructor
  · refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hH (by norm_num : (0:ℝ) ≤ 1/20)).trans ?_
    rw [← Real.rpow_natCast_mul (by positivity)]
    norm_num
  · have hl := Real.rpow_le_rpow (by positivity) ht (by norm_num : (0:ℝ) ≤ 1/10)
    rw [← Real.rpow_natCast_mul hrp.le] at hl
    norm_num at hl
    linarith

/-- The entire final range also lies below sqrt(log Z). -/
theorem final_fit (hx : 1 < X) (hz : 2*X ≤ Z) (hi : 0 < i)
    (hr : 0 < R X) (hle : log i ≤ R X / 3) : (i:ℝ) ≤ Real.sqrt (log Z) := by
  have hXZ : X ≤ Z := by linarith
  have hlog := Real.log_pos (hx.trans_le hXZ)
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hlog.le]
  have hR : R X ≤ log (log Z) :=
    Real.log_le_log (Real.log_pos hx) (Real.log_le_log (zero_lt_one.trans hx) hXZ)
  linarith

theorem Ready.final_band (h : Ready H δ)
    (hx : 1 < X) (hz : 2*X ≤ Z) (hl : (H:ℝ)^(1/20:ℝ) ≤ a*R X)
    (hu : R X / 3 ≤ (H:ℝ)^(1/10:ℝ))
    (d : FixedBands X b a A D (δ^10)) (hi : i ∈ (make a A D (R X) (δ^10)).s) :
    Large H i (narrow (δ^10) i) Z (δ^10) (z δ) := by
  obtain ⟨hl',hu'⟩ := d.edge_bounds hi
  obtain ⟨he,hg⟩ := d.edge_even hi
  have hip : 0 < i := by omega
  have hcount : Ladder.CountAt (i:ℝ) := by
    obtain ⟨k,hk,hk'⟩ := Finset.mem_biUnion.mp hi
    exact d.first.count k hk i ((d.first.grid k hk).inside hk').1
  have hsub : δ^10/32 ≤ δ^10 := by linarith [show 0 ≤ δ^10 by positivity]
  have hfit := final_fit hx hz hip d.pos hu'
  refine h.of_band (by linarith) hip he (hl.trans hl') (hu'.trans hu)
    hfit h.final_width hsub d.small hcount (Ladder.strip_prime _ _) ?_ ?_
  · intro p hp
    obtain ⟨_,h₁,h₂⟩ := (Ladder.mem_strip (hsub.trans d.small)).mp hp
    exact ⟨h₁,h₂.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsub) (Nat.cast_nonneg _))⟩
  · intro p hp h₁ h₂
    exact (Ladder.mem_strip (hsub.trans d.small)).mpr ⟨hp,h₁.le,h₂⟩

/-- The raising component of the two last estimates for the fixed bands. -/
theorem WaveNets.lateRaising (hn : WaveNets W) (ha : LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (ha₀ : 0 < a) (J : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ H : ℕ, H ≤ height X → height X < 2*H →
    ∀ Z : ℝ, 2*X ≤ Z → FixedBands X b a A D ((threshold c H)^10) →
    ∀ i ∈ (make a A D (R X) ((threshold c H)^10)).s,
      ∀ j : ℕ, j+1 < J →
      Ladder.Raised W (narrow ((threshold c H)^10) i) (Z*(i:ℝ)^j) (Z*(i:ℝ)^(j+1))
        (H*i^j) (H*i^(j+1)) ((threshold c H)^10) (z (threshold c H)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((hn.raised ha J).and (ready_eventually hc hc'))
  filter_upwards [Ladder.height_tendsto.eventually_ge_atTop (2*M),
    Ladder.R_tendsto.eventually_ge_atTop (2/a^20),eventually_gt_atTop 1] with X hX hr hx
  intro H hh hh' Z hz d i hi j hj
  obtain ⟨hrise,h⟩ := hM H (by omega)
  obtain ⟨hl,hu⟩ := final_range ha₀ (by linarith [d.positive]) hr hh hh'
  have hg := h.final_band hx hz hl hu d hi
  intros r K u
  exact @hrise i _ Z _ hg j (by omega) r K u

end Chowla.Raise

