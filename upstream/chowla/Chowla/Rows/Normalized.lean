module

public import Chowla.Rows.Before
public import Chowla.Ascent.Word
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The normalized fixed-bin estimate -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

theorem charge_twice {T P : ℕ} {δ x y c : ℝ} (hT : 0 < T) (hP : 0 < P)
    (hd : 0 ≤ δ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : c ≤ δ) :
    (1/(T*P:ℝ)) * charge P (T*P*32) δ (x + 4*c)
      (charge P (T*P*32) δ (x + 4*c) y) ≤
      250000 * (x/T + y/(T*P) + δ) := by
  have ht : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hp : (0:ℝ) < P := by positivity
  have h₁ := mul_le_mul_of_nonneg_right (hc.trans (le_mul_of_one_le_left hd ht)) hp.le
  unfold charge
  push_cast
  field_simp
  linarith only [h₁, mul_nonneg hx hp.le, hy,
    mul_nonneg (mul_nonneg hp.le (zero_le_one.trans ht)) hd]

/-- Rates admitting a fixed dictionary. The cost includes the square of the
number of words because the two selected labels can depend on the same data. -/
def FitsCost (B R δ : ℝ) (H L : ℕ) : Prop :=
  160 * B * R * (log ((L*L:ℕ):ℝ) + 18) ≤ δ^3 * H

theorem rate_of_cost {B R δ : ℝ} {H L : ℕ} (hB : 0 < B) (hR : 1 ≤ R)
    (hd : 0 < δ) (h1 : δ ≤ 1) (h : FitsCost B R δ H L) :
    ∃ D t, Rate B R δ D t ∧ log ((L*L:ℕ):ℝ) + 18 ≤ t*H*δ := by
  have hr : 0 < R := zero_lt_one.trans_le hR
  refine ⟨R / δ, δ^2 / (160 * B * R), ⟨hd, h1, ?_, ?_, by positivity, ?_⟩, ?_⟩
  · exact (one_le_div hd).mpr (h1.trans hR)
  · rw [div_mul_cancel₀ _ hd.ne']
  · field_simp
    exact le_rfl
  unfold FitsCost at h
  field_simp
  linarith only [h]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
include ha hu

theorem before_rate {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hcost : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have h := s.before_raw ha hu a z hy hr hcost hl
  rw [mul_left_comm (maxWeight P B R) 4 τ] at h
  exact h.trans <| charge_twice hT s.P_pos hr.small.le
    (err_nonneg _ _ s.lower_bdd s.lower_nonneg (one_select ha a) (one_view hy.bound H))
    (err_nonneg _ _ s.upper_bdd s.upper_nonneg (one_select hu z) (one_view hy.bound _)) hc

theorem before_bound {T : ℕ} (hT : 0 < T) (hy : Fit u F Y τ) (hd : 0 < δ)
    (h1 : δ ≤ 1) (hB : 0 < B) (hcost : FitsCost B R δ H (Fintype.card α))
    (hl : 3*P*(T*128) ≤ F) (hc : maxWeight P B R * τ ≤ δ) :
    Combine.before u T P H W (s.record z) (s.decode A U) Y ≤ 250000 *
      (err u (T*128) (lowerW b W P) (select A a) (view H Y) / T +
       err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y) / (T*P) + δ) := by
  have hR : 1 ≤ R := (le_add_of_nonneg_right (by positivity)).trans s.band_bound
  obtain ⟨D, t, hr, ht⟩ := rate_of_cost hB hR hd h1 hcost
  rw [← Fintype.card_prod] at ht
  exact s.before_rate ha hu a z hT hy hr ht hl hc

end Setting

theorem ascent_err (u : Cut) (k : ℕ) (a : Ascent.Code H) (hy : UnitBound Y)
    (hw : Bdd fun _ n => W n) :
    err u k W a.read (view H Y) = k * Ascent.err u k Y W a := by
  have hb := Ascent.blockLoss_bdd a hy.bdd hw
  rw [err_comm]
  unfold err distance Ascent.err
  simp only [expect_eq_sum_div_card, card_univ, Fintype.card_fin]
  change I u k (fun X n => Ascent.blockLoss Y W a X n / (H:ℝ)) = _
  simp only [div_eq_mul_inv]
  rw [I_mul_const u k hb]
  by_cases hk : k = 0
  · subst k
    obtain ⟨C,hc⟩ := hb
    have hz := I_abs_bound u 0 hc
    rw [Nat.cast_zero, zero_mul, abs_nonpos_iff] at hz
    simp [hz]
  rw [mul_inv_rev]
  have hk' : (k:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  field_simp

end Chowla.Rows
