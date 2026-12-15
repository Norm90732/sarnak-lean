module

public import Chowla.Paper.Pigeonhole.Tags
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Keeping one ratio with enough harmonic weight -/

@[expose] public section
noncomputable section
open Filter Finset
open scoped Classical

namespace Chowla.Paper.Pigeonhole
open Gram

def matchedSlots (H J : ℕ) (ξ : ℝ) (t : ℕ × ℕ) :=
  (slots H J).filter (Match ξ t)

variable {ξ ε : ℝ} {H J : ℕ} {F : Finset (ℕ × ℕ)}

lemma slots_cover (hξ : 0 < ξ) (hF : ∀ k ∈ slots H J, ∃ t ∈ F, Match ξ t k) :
    (∑ k ∈ slots H J, slotWeight ξ k) ≤
      ∑ t ∈ F, ∑ k ∈ matchedSlots H J ξ t, slotWeight ξ k := by
  unfold matchedSlots
  simp_rw [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨t,ht,ht'⟩ := hF k hk
  refine le_trans (b := if Match ξ t k then slotWeight ξ k else 0) (by rw [ite_eq_left ht']) ?_
  exact single_le_sum (f := fun t => if Match ξ t k then slotWeight ξ k else 0)
    (fun i _ => by unfold slotWeight; split <;> positivity) ht

lemma heavy_tag (hξ : 0 < ξ) (he : 0 < ε)
    (hF : ∀ᶠ k : ℕ in atTop, ∃ t ∈ F, Match ξ t k) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, ∃ t ∈ F,
      10^6 < (∑ k ∈ matchedSlots H J ξ t, slotWeight ξ k)*ε^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt ((F.card:ℝ)*10^6 / (ξ/512 * ε^2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ/512*ε^2)).mp hJ
  rw [← mul_assoc] at h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hF
  refine ⟨J,?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0,
    firstSlot_atTop.eventually_ge_atTop N] with H hH hn
  have hs := slots_cover (H := H) (J := J) hξ
    (fun k hk => hN k (hn.trans (mem_Ico.mp hk).1))
  have ht := h.trans_le (mul_le_mul_of_nonneg_right
    ((slot_sum hH hξ.le J).trans hs) (sq_nonneg _))
  by_contra! hh
  apply (not_le.mpr ht)
  rw [sum_mul]
  have hp := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul] at hp
  exact hp

end Chowla.Paper.Pigeonhole
