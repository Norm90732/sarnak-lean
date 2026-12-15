module

public import Chowla.Paper.Pigeonhole.Families
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Weighted removal with a freely chosen large ratio

Fix a lower bound D for the ratio. Both the strip location and the
ratio lie in a finite menu, independent of H. After choosing H we
take one tag with enough harmonic weight, then use the existing
four-way removal estimate at every sufficiently large center X.
-/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Gram Ladder Levels Levels.Band Levels.Harmonic

variable {W : Waves} {u B H L k : ℕ} {δ R X : ℝ}

private lemma choice_at_slot (hB : 2 ≤ B) (hH : 0 < H)
    (hs : Ready u B H (width δ) R L k)
    (ha : Removes W (Wave.weighted H) (upper u B H (width δ) k) X H (goal δ))
    (hb : Removes W (Wave.weighted H) (lower u B H (width δ) k) X H (goal δ))
    (hc : Removes W (Wave.weighted H) (upper u B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ))
    (hd : Removes W (Wave.weighted H) (lower u B H (width δ) k) ((B:ℝ)*X) (B*H) (goal δ)) :
    Choice W B H X δ L (512/width δ) (2^k*u)
      (upper u B H (width δ) k) (lower u B H (width δ) k) := by
  have hu := hs.base
  have hM : 0 < 2^k*u*B*H := by positivity
  exact ⟨hs.base, hs.large, hs.small, hs.dense.prime, hs.dense'.prime, hs.dense.nonempty,
    hs.dense'.nonempty, Ready.separate hB, band_range _ _ _, band_range _ _ _,
    band_coprime hM _ _, band_coprime hM _ _, hs.dense.density', hs.dense.cap, hs.count,
    ha,hb,hc,hd⟩

private theorem choice_for_tag (hnet : PolyNet W) (hu : 0 < u) (hB : 2 ≤ B)
    (hd : Small δ) (L J : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      10^6 < (∑ i ∈ matchedSlots H J (width δ) (u,B), slotWeight (width δ) i)*(goal δ)^2 →
      ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
        Choice W B H X δ L (512/width δ) C P Q := by
  have hB' : 0 < B := by omega
  have hξ : 0 < width δ := pow_pos hd.pos _
  have he := goal_pos δ
  obtain ⟨A,ρ,hρ,hpar⟩ := parameters hnet hB' hξ he
  filter_upwards [hpar,eventual_ready hu hB' hξ J L A,eventually_gt_atTop 0] with H hp hs hH
  intro hsum
  obtain ⟨hwin,hpr,hr,hR⟩ := hp
  obtain ⟨hp,hq⟩ := matched_bands hB' hs
  obtain ⟨hl,hl'⟩ := matched_auxiliary hB' hs hr
  have hw (i : ℕ) (_ : i ∈ matchedSlots H J (width δ) (u,B)) : 0 ≤ slotWeight (width δ) i :=
    div_nonneg hξ.le (by positivity)
  have hS : 0 < ∑ i ∈ matchedSlots H J (width δ) (u,B), slotWeight (width δ) i :=
    pos_of_mul_pos_left ((show (0:ℝ)<10^6 by norm_num).trans hsum) (sq_nonneg _)
  have hb := weighted_budget hS hsum hR hρ
  filter_upwards [weightedFour hw he.le hp hq hwin hpr hl hl' hb,
    eventually_gt_atTop 0] with X hsel hX
  have hx : X ≤ (B:ℝ)*X := le_mul_of_one_le_left hX.le (by exact_mod_cast hB')
  obtain ⟨k,hk,ha,hb,hc,hd⟩ := hsel _ hx
  exact ⟨_,_,_,choice_at_slot hB hH (hs k hk) ha hb hc hd⟩

/-- An arbitrarily large integer ratio, with the elementary dyadic prime count. -/
theorem schedule (hnet : PolyNet W) {D : ℕ} (hD : 2 ≤ D)
    (hd : Small δ) (L : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ B : ℕ, D ≤ B ∧ ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
      Choice W B H X δ L (512/width δ) C P Q := by
  have hξ : 0 < width δ := pow_pos hd.pos _
  have hu : width δ ≤ 1/2 := hd.width_sq.trans (hd.square_small.trans (by norm_num))
  obtain ⟨F,hF,hk⟩ := tags hξ hu hD
  obtain ⟨J,hJ⟩ := heavy_tag hξ (goal_pos δ) hk
  have ha : ∀ᶠ H : ℕ in atTop, ∀ t ∈ F,
      10^6 < (∑ i ∈ matchedSlots H J (width δ) t, slotWeight (width δ) i)*(goal δ)^2 →
      ∀ᶠ X : ℝ in atTop, ∃ (C : ℕ) (P Q : Finset ℕ),
        Choice W t.2 H X δ L (512/width δ) C P Q := by
    refine (eventually_all_finset F).mpr fun t ht => ?_
    exact choice_for_tag hnet (hF t ht).1 (hD.trans (hF t ht).2) hd L J
  filter_upwards [ha,hJ] with H hp hs
  obtain ⟨t,ht,hsum⟩ := hs
  exact ⟨t.2,(hF t ht).2,hp t ht hsum⟩

end Chowla.Paper.Pigeonhole
