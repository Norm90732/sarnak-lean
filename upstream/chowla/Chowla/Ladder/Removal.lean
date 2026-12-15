module

public import Chowla.Ladder.Windows
public import Chowla.Ladder.Budget

/-! # Supplying simultaneous mark removal from prime counts and wave nets -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Band

variable {Z c δ : ℝ} {H j k ℓ : ℕ} {W : Waves}

/-- All the controls needed to select a single index at the two lengths. -/
structure Available (H ℓ : ℕ) (Z δ : ℝ) : Prop where
  size : H ≤ 2^ℓ*H
  small : Small δ
  center : 1 < Z
  large : ∀ k ∈ indices H, ℓ < k
  prime : ∀ k ∈ indices H, ∀ j : ℕ, k-ℓ ≤ j → j ≤ k →
    2^ℓ*H ≤ 2^j ∧
    allowance δ k ≤ mass (row (width δ) j) ∧
    (mass (row (width δ) j))⁻¹ ≤ scale H ∧
    (Erase.modulus (row (width δ) j):ℝ)^2 ≤ Z/32

theorem mass_control (r : Room H) (hc : c ≤ 1) (hu : Usable c H)
    (hi : Index H k) (g : Gap H ℓ) (hj : k-ℓ ≤ j) (hj' : j ≤ k)
    (ht : CountAt ((2:ℝ)^j)) :
    allowance (threshold c H) k ≤ mass (row (width (threshold c H)) j) ∧
    (mass (row (width (threshold c H)) j))⁻¹ ≤ scale H := by
  let δ := threshold c H
  have hd := hu.ready.small
  have hl := (hu.index k ℓ hi g).1
  have hjp : 0 < j := by omega
  have hkp : 0 < k := by omega
  have hp : 1 < (↑(2^j:ℕ):ℝ) := by
    push_cast
    exact one_lt_pow₀ (by norm_num) hjp.ne'
  have hlog := Real.log_pos hp
  have h₁ : 100 * Real.log H ≤ Real.log (↑(2^j:ℕ):ℝ)^2 := by
    push_cast
    exact (r.growth hi g hj).2
  have hr : 0 < R H := by linarith [r.loglog]
  have h₂ : 100 / Real.log (↑(2^j:ℕ):ℝ)^2 ≤ width δ := by
    apply le_trans _ (r.threshold_control hc).1
    rw [div_le_div_iff₀ (by positivity) hr]
    linarith [r.loglog_le]
  have hn : CountAt (↑(2^j:ℕ):ℝ) := by push_cast; exact ht
  have h₃ := strip_lower hp hn hd.width_one h₂
  have h₄ : Real.log (↑(2^j:ℕ):ℝ) ≤ (k:ℝ) := by
    push_cast
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) (show Real.log 2 ≤ 1 by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
        (Nat.cast_le.mpr hj')
  have hs : allowance δ k ≤ mass (row (width δ) j) :=
    (div_le_div_of_nonneg_left (width_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 64))).trans h₃
  refine ⟨hs,?_⟩
  have hw : 1/R H ≤ width δ := (r.threshold_control hc).1
  have h₅ : (scale H)⁻¹ ≤ allowance δ k := by
    have hp' := zero_lt_one.trans_le r.scale_one
    rw [allowance,← one_div]
    apply le_trans _ (div_le_div_of_nonneg_right hw (by positivity : 0 ≤ 64*(k:ℝ)))
    rw [← div_mul_eq_div_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have hv : (k:ℝ) ≤ right H := hi.2
    calc
      _ = 64 * (k:ℝ) * R H := by ring
      _ ≤ 64 * right H * Real.log H := mul_le_mul
        (mul_le_mul_of_nonneg_left hv (by norm_num)) r.loglog_le hr.le
        (by unfold right; positivity)
      _ ≤ _ := r.exponent
  have hl' := h₅.trans hs
  have hs' := inv_anti₀ (inv_pos.mpr (zero_lt_one.trans_le r.scale_one)) hl'
  simpa only [inv_inv] using hs'

theorem available_eventually (hθ : Theta) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Available H ℓ Z (threshold c H) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 hθ.count
  filter_upwards [usable_eventually hc hc',room_eventually,uniform_scale,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop A] with H hu r hs hH
  intro Z hz hr hh ht ℓ g
  obtain ⟨hl,hf⟩ := hs Z hz hr hh ht
  have hle : H ≤ 2^ℓ*H := Nat.le_mul_of_pos_left _ (by positivity)
  refine ⟨hle,hu.ready.small,hz,fun k h => (hu.index k ℓ (mem_indices h) g).1,?_⟩
  intro k hk j hj hj'
  have hi := mem_indices hk
  have h₁ := (r.growth hi g hj).1
  have h₂ := band_below_sqrt hi le_rfl hz hf
  have h₃ : A ≤ (2:ℝ)^j := hH.trans (by exact_mod_cast hle.trans h₁)
  have hm := mass_control r hc'.le hu hi g hj hj' (hA _ h₃)
  exact ⟨h₁,hm.1,hm.2,period_small hz hl h₂ hj'⟩

namespace Available
variable (D : Available H ℓ Z δ)
include D

theorem bands (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Bands (indices H) (fun k => row (width δ) (k-t)) (allowance δ) where
  prime _ _ := strip_prime _ _
  nonempty := by
    intro k hk
    have h₁ := D.large k hk
    have hp : 0 < allowance δ k := by
      have hδ := D.small.pos
      have hkp : 0 < k := by omega
      unfold allowance width
      positivity
    exact nonempty_of_mass_pos (hp.trans_le
      (D.prime k hk (k-t) (by omega) (by omega)).2.1)
  small _ _ := strip_upper (by positivity) _
  disjoint := by
    intro i hi j hj h
    have h₁ := D.large i hi
    have h₂ := D.large j hj
    exact row_disjoint _ (by omega)
  weight k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.1

theorem large_at (t : ℕ) (ht : t ≤ ℓ) :
    Gram.Large (indices H) (fun k => row (width δ) (k-t))
      Z ((2:ℝ)^ℓ*Z) H (2^ℓ*H) (scale H) where
  reciprocal k hk := (D.prime k hk (k-t) (by omega) (by omega)).2.2.1
  period := by
    intro k hk
    have hlo : Z ≤ (2:ℝ)^ℓ*Z :=
      le_mul_of_one_le_left (zero_le_one.trans D.center.le) (one_le_pow₀ (by norm_num))
    rw [min_eq_left hlo]
    exact (D.prime k hk (k-t) (by omega) (by omega)).2.2.2
  lower := by
    intro k hk p hp
    rw [max_eq_right D.size]
    exact (D.prime k hk (k-t) (by omega) (by omega)).1.trans
      (strip_dyadic _ _ _ hp).1

end Available

/-- The simultaneous selection in §A.3 requires just theta and nets. -/
theorem selector_eventually (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
      (H:ℝ) ≤ 2*(R Z)^12 → ∀ ℓ : ℕ, Gap H ℓ → Selector W Z H ℓ (threshold c H) := by
  filter_upwards [available_eventually hθ hc hc',hn.windows,room_eventually] with H h₁ h₂ r
  intro Z hz hr hh ht ℓ g f hf
  have D := h₁ Z hz hr hh ht ℓ g
  have hleft := D.bands 0 (Nat.zero_le _)
  have hright := D.bands ℓ le_rfl
  obtain ⟨k,hk,hp,hq,hp',_⟩ := Gram.four (fun k _ => allowance_nonneg _ k)
    (goal_pos (threshold c H)).le (f := f) hf hleft hright (h₂ ℓ g Z hh)
    (D.large_at 0 (Nat.zero_le _)) (D.large_at ℓ le_rfl) (selection_price r hc'.le)
  exact ⟨k,_,_,_,mem_indices hk,row_range D.small.width_one (hleft.nonempty k hk),
    row_full D.small.width_one k,row_range D.small.width_one (hright.nonempty k hk),
    le_rfl,hp,hq,hp'⟩

/-- The remaining analytic input at the small lengths. -/
def EarlyRaising (W : Waves) (c : ℝ) : Prop :=
  ∀ᶠ H : ℕ in atTop, ∀ Z : ℝ, 1 < Z → 0 < R Z → 64*(H:ℝ) ≤ Z →
    (H:ℝ) ≤ 2*(R Z)^12 → RaiseAt W Z H (threshold c H)

theorem early_supply (hθ : Theta) (hn : Nets W) (hc : 0 < c) (hc' : c < 1)
    (hr : EarlyRaising W c) : ∃ M, Early W c M := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((selector_eventually hθ hn hc hc').and hr)
  refine ⟨M,?_⟩
  intro H hh Z hz hR h₁ h₂ ℓ g
  exact ⟨(hM H hh).1 Z hz hR h₁ h₂ ℓ g,(hM H hh).2 Z hz hR h₁ h₂⟩

end Chowla.Ladder
