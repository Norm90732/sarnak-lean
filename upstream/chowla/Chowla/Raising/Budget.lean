module

public import Chowla.Raising.Single
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit numerical conditions sufficient for raising -/

@[expose] public section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Entropy Entropy.Row

lemma absorb_constant {z : ℝ} (hz : 100 ≤ z) :
    40000000 * (exp (Real.sqrt z))^2 * exp (-z) ≤ exp (-z/2) := by
  have hc : 40000000 ≤ exp 30 := by
    calc
      _ ≤ (2:ℝ)^30 := by norm_num
      _ ≤ (exp 1)^30 := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le _
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have hs : 2 * Real.sqrt z ≤ z / 2 - 30 := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ z), sq_nonneg (Real.sqrt z - 10)]
  calc
    _ ≤ exp 30 * (exp (Real.sqrt z))^2 * exp (-z) := by gcongr
    _ ≤ _ := by
      rw [sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)

namespace Stage

variable {S : Stage} {z η L t K D : ℝ} {n : ℕ}

lemma netError_le (hK : 0 ≤ K) (ht : 0 < t) (hn : 0 < n)
    (hη : η ≤ t) (hln : log (4 * S.h) ≤ n * t^2) :
    netError S.h n (2*K) η t ≤ 44 * K * t := by
  have hs : log (4 * S.h) / (n*t) ≤ t := (div_le_iff₀ (by positivity)).mpr
    (hln.trans_eq (by ring))
  unfold netError
  linarith only [mul_le_mul_of_nonneg_left hη hK, mul_le_mul_of_nonneg_left hs hK]

lemma price_le (hK : 0 ≤ K) (ht : 0 ≤ t) {δ : ℝ} (hδ : δ ≤ 44*K*t)
    (hi : S.infoError D ≤ t^2) (hg : S.drift * (S.B:ℝ)^2 ≤ t)
    (hm : (S.P.card:ℝ)⁻¹ ≤ t) :
    5 * S.price K δ D t ≤ 40000000 * K^2 * t := by
  have h₁ : Real.sqrt (S.infoError D) ≤ t := (Real.sqrt_le_left ht).mpr hi
  have h₂ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg K)
  have h₃ := mul_le_mul_of_nonneg_right hg (sq_nonneg K)
  have h₄ := mul_le_mul_of_nonneg_right hm (sq_nonneg K)
  have h₅ := mul_le_mul_of_nonneg_left hδ hK
  unfold price gridError localError
  rw [div_eq_mul_inv]
  linarith only [h₂, h₃, h₄, h₅, mul_nonneg (sq_nonneg K) ht]

/-- All the approximation, sampling and grid errors may be compared
directly to `exp (-z)` before accounting for the cost allowance. -/
theorem Budget.of_bounds (hz : 100 ≤ z) (hn : 0 < n) (hη : 0 ≤ η) (hmesh : η ≤ exp (-z))
    (hln : log (4 * S.h) ≤ n * exp (-z)^2)
    (hD : 1 ≤ S.messageCap (n * L))
    (hi : S.infoError (S.messageCap (n * L)) ≤ exp (-z)^2)
    (hg : S.drift * (S.B:ℝ)^2 ≤ exp (-z))
    (hm : (S.P.card:ℝ)⁻¹ ≤ exp (-z)) :
    S.Budget z n η L (exp (-z)) := by
  have ht := Real.exp_pos (-z)
  have hs : exp (-z) ≤ 1/3 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp z])
  refine ⟨hn, hη, ht, hs, hD, hi.trans (by nlinarith), ?_⟩
  exact (price_le (Real.exp_pos _).le ht.le
    (netError_le (Real.exp_pos _).le ht hn hmesh hln) hi hg hm).trans (absorb_constant hz)

end Stage
end Chowla.Raise

