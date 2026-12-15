module

public import Chowla.Entropy.Dictionary
public import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Geometric inputs to the contraction for divisor rows

The bound on the posterior comes from pairs with equal weight in each
slot. A different step has a large factor coprime to the original step,
so two distinct rows meet at most once.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

section Slots

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Every positive summand has a distinct partner with equal weight. -/
theorem double_le_sum_of_partners {T : Type*} [Fintype T] {g : T → ℝ}
    (hg : ∀ r, 0 ≤ g r)
    (hpair : ∀ r, g r ≠ 0 → ∃ s, s ≠ r ∧ g s = g r) (r : T) :
    2 * g r ≤ ∑ s, g s := by
  classical
  by_cases hr : g r = 0
  · rw [hr, mul_zero]
    exact sum_nonneg fun s _ => hg s
  obtain ⟨s, hsr, hs⟩ := hpair r hr
  have h := sum_le_sum_of_subset_of_nonneg (f := g)
    (show ({s,r} : Finset T) ⊆ univ from subset_univ _) (fun j _ _ => hg j)
  simpa only [sum_pair hsr, hs, two_mul] using h

/-- A nonnegative product of paired slot weights has no posterior atom
larger than two to the negative number of slots. -/
theorem post_le_of_doubled_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, 2 * g i r ≤ ∑ s, g i s)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
  have hmass : rowMass w = a * ∏ i, ∑ r, g i r := by
    simp only [rowMass, hw, ← mul_sum, Fintype.prod_sum]
  have hd : 2 ^ Fintype.card ι * w d ≤ rowMass w := by
    rw [hw d, hmass, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ ha
    have h := prod_le_prod₀ (s := univ)
      (f := fun i => 2 * g i (d i)) (g := fun i => ∑ r, g i r)
      (fun i _ => mul_nonneg (by norm_num) (hg _ _))
      (fun i _ => hpair i (d i))
    simpa only [prod_mul_distrib, prod_const, card_univ] using h
  have hm : 0 ≤ rowMass w := by
    rw [hmass]
    exact mul_nonneg ha (prod_nonneg fun i _ => sum_nonneg fun r _ => hg i r)
  unfold post
  rcases hm.eq_or_lt with h | h
  · rw [← h, div_zero]
    positivity
  rw [div_le_iff₀ h, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  rwa [mul_comm]

/-- In particular, equal-weight partners in each slot suffice. -/
theorem post_le_of_paired_slots (w : (∀ i, R i) → ℝ)
    (a : ℝ) (g : ∀ i, R i → ℝ) (ha : 0 ≤ a)
    (hg : ∀ i r, 0 ≤ g i r)
    (hpair : ∀ i r, g i r ≠ 0 → ∃ s, s ≠ r ∧ g i s = g i r)
    (hw : ∀ d, w d = a * ∏ i, g i (d i)) (d : ∀ i, R i) :
    post w d ≤ ((2 : ℝ) ^ Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a g ha hg
    (fun i => double_le_sum_of_partners (hg i) (hpair i)) hw d

end Slots

/-- At each public label a pair of distinct rows can share at most one
position of positive weight. -/
def SingleIntersections {B V D : Type*} (w : B → V → D → ℝ) : Prop :=
  ∀ b d e, d ≠ e → ∀ v v', w b v d ≠ 0 → w b v e ≠ 0 →
    w b v' d ≠ 0 → w b v' e ≠ 0 → v = v'

variable {B V D : Type*} {N H : ℕ}

/-- Arithmetic sufficient condition for the incidence bound. We only need
the extra factor to be coprime to the first step and at least H. -/
theorem singleIntersections_of_steps {w : B → Fin N → D → ℝ}
    (step : D → ℕ) (start : B → D → ℕ)
    (hsize : ∀ d, N ≤ step d * H)
    (hsep : ∀ d e, d ≠ e → ∃ r, r ∣ step e ∧ (step d).Coprime r ∧ H ≤ r)
    (hhit : ∀ b v d, w b v d ≠ 0 → (v : ℕ) ≡ start b d [MOD step d]) :
    SingleIntersections w := by
  intro b d e hde v v' h₁ h₂ h₃ h₄
  obtain ⟨r, hr, hcop, hHr⟩ := hsep d e hde
  have hd : (v : ℕ) ≡ (v' : ℕ) [MOD step d] :=
    (hhit b v d h₁).trans (hhit b v' d h₃).symm
  have he : (v : ℕ) ≡ (v' : ℕ) [MOD step e] :=
    (hhit b v e h₂).trans (hhit b v' e h₄).symm
  have hboth := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hd, he.of_dvd hr⟩
  have hlen : N ≤ step d * r := (hsize d).trans (Nat.mul_le_mul_left _ hHr)
  exact Fin.ext (hboth.eq_of_lt_of_lt (v.isLt.trans_le hlen) (v'.isLt.trans_le hlen))

theorem SingleIntersections.overlap_le [Fintype V] [Fintype D] {w : B → V → D → ℝ}
    (hs : SingleIntersections w) {κ : D → ℝ} {β : ℝ}
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hw : ∀ b v d, 0 ≤ w b v d) (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (b : B) (d e : D) (hde : d ≠ e) :
    (∑ v, w b v d * post (w b v) e) ≤ κ d * β := by
  classical
  by_cases h : ∃ v, w b v d ≠ 0 ∧ w b v e ≠ 0
  · obtain ⟨v, hd, he⟩ := h
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · exact mul_le_mul (hcap b v d) (hβ b v e) (post_nonneg (hw b v) e) (hκ d)
    intro j _ hj
    by_cases hd' : w b j d = 0
    · rw [hd', zero_mul]
    have he' : w b j e = 0 := by
      by_contra he'
      exact hj (hs b d e hde j v hd' he' hd he)
    simp [post, he']
  · have hzero (v : V) : w b v d * post (w b v) e = 0 := by
      by_cases hd : w b v d = 0
      · rw [hd, zero_mul]
      have he : w b v e = 0 := by
        by_contra he
        exact h ⟨v, hd, he⟩
      simp [post, he]
    simp only [hzero, sum_const_zero]
    exact mul_nonneg (hκ d) hb

end Chowla.Entropy
