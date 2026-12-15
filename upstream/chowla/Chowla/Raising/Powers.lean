module

public import Chowla.Raising.Budget

/-! # Entropy budget for the large-prime regime

The auxiliary scale `u = H^(1/100)` lets us check the inequalities at
fixed integral powers. The number of samples can be taken to be `⌈u^14⌉`
at every bounded level.
-/

@[expose] public section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Entropy Entropy.Row

/-- A common choice of sample count at all levels. -/
def samples (u : ℝ) : ℕ := ⌈u^14⌉₊

namespace Stage

/-- Quantitative conditions needed only for the entropy budget. -/
structure Room (S : Stage) (u z : ℝ) : Prop where
  large : 100 ≤ u
  height : 100 ≤ z
  cost : exp z ≤ u
  base : u^100 ≤ S.B
  length : u^100 ≤ S.h
  logB : 1 ≤ log (S.B:ℝ)
  logBase : log S.B ≤ u^10
  logLength : log (4*S.h) ≤ u^11
  count : (S.B:ℝ) ≤ 32 * exp z * log S.B * S.P.card

namespace Room
variable {S : Stage} {u z C : ℝ} (h : S.Room u z)
include h

lemma pos : 0 < u := by linarith [h.large]
lemma one : 1 ≤ u := by linarith [h.large]

lemma base_large : u ≤ S.B := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.base
lemma length_large : u ≤ S.h := (le_self_pow₀ h.one (by decide : 100 ≠ 0)).trans h.length

lemma base_pos : 0 < S.B := Nat.cast_pos.mp (h.pos.trans_le h.base_large)
lemma length_pos : 0 < S.h := Nat.cast_pos.mp (h.pos.trans_le h.length_large)

lemma inv_le : u⁻¹ ≤ exp (-z) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) h.cost

lemma card_growth : (S.B:ℝ) ≤ u^12 * S.P.card := by
  refine h.count.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have huo := h.pos
  calc
    _ ≤ u * u * u^10 := by
      refine mul_le_mul ?_ h.logBase (zero_le_one.trans h.logB) (by positivity)
      exact mul_le_mul (by linarith [h.large]) h.cost (Real.exp_pos _).le h.pos.le
    _ = _ := by ring

lemma card_large : u ≤ S.P.card := by
  apply le_of_mul_le_mul_left _ (pow_pos h.pos 12)
  calc
    _ = u^13 := by ring
    _ ≤ u^100 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 100)
    _ ≤ _ := h.base.trans h.card_growth

lemma card_inv : (S.P.card:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.card_large).trans h.inv_le

lemma sample_pos : 0 < samples u := Nat.ceil_pos.mpr (pow_pos h.pos _)

lemma sample_fit : log (4 * S.h) ≤ samples u * exp (-z)^2 := by
  have hu := h.pos
  have hn : u^14 ≤ (samples u:ℝ) := Nat.le_ceil _
  calc
    _ ≤ u^11 := h.logLength
    _ ≤ u^12 := pow_le_pow_right₀ h.one (by decide : 11 ≤ 12)
    _ = u^14 * (u⁻¹)^2 := by field_simp
    _ ≤ _ := by
      exact mul_le_mul hn (pow_le_pow_left₀ (by positivity) h.inv_le _)
        (sq_nonneg _) (Nat.cast_nonneg _)

lemma sample_bound : (samples u:ℝ) ≤ 2 * u^14 := by
  have hs := Nat.ceil_lt_add_one (show 0 ≤ u^14 from (pow_pos h.pos _).le)
  unfold samples
  linarith [one_le_pow₀ h.one (n := 14)]

lemma mesh_le : (S.h:ℝ)⁻¹ ≤ exp (-z) :=
  (inv_anti₀ h.pos h.length_large).trans h.inv_le

lemma log_twice : log (2 * (S.B:ℝ)) ≤ u^11 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  rw [Real.log_mul (by norm_num) h₀.ne']
  have h₁ : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ := mul_le_mul_of_nonneg_right (show 2 ≤ u by linarith [h.large])
    (pow_pos h.pos 10).le
  rw [pow_succ' u 10]
  linarith [one_le_pow₀ h.one (n := 10), h.logBase]

lemma entropy_limits (hC : 0 ≤ C) (hCu : C ≤ u) :
    1 ≤ S.messageCap (samples u * (C * log (4 * S.h))) ∧
    S.messageCap (samples u * (C * log (4 * S.h))) ≤ u^27 := by
  have h₀ : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hl : 0 ≤ log (4*(S.h:ℝ)) := Real.log_nonneg
    (by linarith [h.length_large, h.large])
  unfold messageCap
  constructor
  · refine le_add_of_le_of_nonneg (h.logB.trans ?_) (by positivity)
    exact Real.log_le_log h₀ (by linarith)
  have hu := h.pos
  calc
    _ ≤ u^11 + 2 * u^14 * (u * u^11) :=
      add_le_add h.log_twice (mul_le_mul h.sample_bound
        (mul_le_mul hCu h.logLength hl hu.le) (by positivity) (by positivity))
    _ ≤ u^27 := by
      have h₁ := pow_le_pow_right₀ h.one (by decide : 11 ≤ 26)
      have h₂ := mul_le_mul_of_nonneg_right (show 3 ≤ u by linarith [h.large]) (pow_pos hu 26).le
      linarith only [h₁, h₂]

lemma overlap_scaled :
    overlapCap S.N S.B * u^100 ≤ 5 * (S.B:ℝ) := by
  have hb : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hh : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  rw [overlapCap, N, Nat.cast_mul, add_mul, one_mul]
  have hv : 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * u^100 ≤ 4 * S.B := by
    calc
      _ ≤ 4 * (S.B:ℝ)^2 / (S.B * (S.h:ℝ)) * S.h :=
        mul_le_mul_of_nonneg_left h.length (by positivity)
      _ = _ := by field_simp
  linarith [h.base]

lemma overlap_small :
    overlapCap S.N S.B / S.P.card ≤ ((u^29)⁻¹)^2 := by
  have hu := h.pos
  have hm : 0 < (S.P.card:ℝ) := hu.trans_le h.card_large
  rw [inv_pow, ← one_div, div_le_div_iff₀ hm (by positivity), one_mul, ← pow_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hu 42)
  calc
    _ = overlapCap S.N S.B * u^100 := by ring
    _ ≤ 5 * (S.B:ℝ) := h.overlap_scaled
    _ ≤ 5 * (u^12 * S.P.card) := mul_le_mul_of_nonneg_left h.card_growth (by norm_num)
    _ ≤ u^42 * S.P.card := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hm.le
      calc
        _ ≤ u * u^12 := mul_le_mul_of_nonneg_right (by linarith [h.large]) (by positivity)
        _ = u^13 := by ring
        _ ≤ u^42 := pow_le_pow_right₀ h.one (by decide : 13 ≤ 42)

lemma information (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.infoError (S.messageCap (samples u * (C * log (4 * S.h)))) ≤ exp (-z)^2 := by
  have hu := h.pos
  obtain ⟨h₁,h₂⟩ := h.entropy_limits hC hCu
  rw [infoError, rowError, add_zero]
  calc
    _ ≤ u^27 * (u^29)⁻¹ := mul_le_mul h₂
      ((Real.sqrt_le_left (by positivity)).mpr h.overlap_small)
      (Real.sqrt_nonneg _) (by positivity)
    _ = (u⁻¹)^2 := by field_simp
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.inv_le _

lemma budget (hC : 0 ≤ C) (hCu : C ≤ u) (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) :=
  Budget.of_bounds h.height h.sample_pos (by positivity) h.mesh_le h.sample_fit
    (h.entropy_limits hC hCu).1 (h.information hC hCu) hg h.card_inv

end Room
end Stage
end Chowla.Raise

