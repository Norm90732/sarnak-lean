module

public import Chowla.Levels.Constants

/-! # Scalar estimates for one move

The inputs in RaiseBound are one-sided consequences of the three estimates
in Lemma A.5. The norm bound for lowering is derived from them, including
its error constant.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

/-- Here v is the norm after lowering, c the norm of the raised test,
r the real part of its lowered pairing against the original test,
and b the norm after raising and lowering. -/
structure RaiseBound (ε v c r b : ℝ) : Prop where
  top : c ^ 2 ≤ v ^ 2 + ε ^ 2
  cross : v ^ 2 - ε ^ 2 ≤ r
  back : b ^ 2 ≤ v ^ 2 + ε ^ 2

namespace RaiseBound

variable {ε v c r b a : ℝ}

/-- A direct conversion from the sum-of-errors form of Lemma A.5. -/
theorem of_sum (err : |c ^ 2 - v ^ 2| + |r - v ^ 2| + max 0 (b ^ 2 - v ^ 2) ≤ ε ^ 2) :
    RaiseBound ε v c r b := by
  have hc := abs_nonneg (c ^ 2 - v ^ 2)
  have hr := abs_nonneg (r - v ^ 2)
  have hb : 0 ≤ max 0 (b ^ 2 - v ^ 2) := le_max_left _ _
  constructor
  · linarith [le_abs_self (c ^ 2 - v ^ 2)]
  · linarith [neg_le_abs (r - v ^ 2)]
  · linarith [le_max_right (0:ℝ) (b ^ 2 - v ^ 2)]

theorem raised_le (e : RaiseBound ε v c r b) (hv : 0 ≤ v) (he : 0 ≤ ε) :
    c ≤ v + ε := by
  by_contra! h
  nlinarith only [e.top, mul_nonneg hv he,
    mul_pos (sub_pos.mpr h) (show 0 < c + (v + ε) by linarith)]

/-- Test the square of the difference with the lowered raised word. -/
theorem lowered_le (e : RaiseBound ε v c r b) (ha : 0 ≤ a) (he : 0 ≤ ε)
    (hd : 0 ≤ a ^ 2 - 2 * r + b ^ 2) : v ≤ a + 2 * ε := by
  have hv : v ^ 2 ≤ a ^ 2 + 3 * ε ^ 2 := by linarith [e.cross, e.back]
  by_contra! h
  nlinarith only [hv, mul_nonneg ha he, sq_nonneg ε,
    mul_pos (sub_pos.mpr h) (show 0 < v + (a + 2 * ε) by linarith)]

end RaiseBound

namespace Params

/-- The denominator in the move that keeps the level unchanged. -/
def divisor (p : Params) (v : ℝ) : ℝ := 1 - p.θ * (1 - p.θ) * v ^ 2

end Params

namespace Regular

variable {p : Params} (h : Regular p)
include h

theorem down_cost {j : ℕ} (hj : j ≤ p.J) :
    (1 + p.g) / p.ratio j * 3 ≤ p.factor := by
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ (h.ratio_pos hj) h.q_pos]
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le h.q_pos.le, h.q_pos]

theorem large_of_not_down {j : ℕ} (hj : j ≤ p.J) {v : ℝ} (hv : 0 ≤ v)
    (fail : p.ratio j / (1 + p.g) < v) : p.q / 3 < v := by
  rw [div_lt_iff₀ (by linarith [h.g_pos])] at fail
  linarith [h.ratio_lower hj, mul_le_mul_of_nonneg_right h.g_le hv]

theorem up_cost {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 / (v + p.ε)) * 2 ≤ p.factor := by
  have hpos : 0 < v + p.ε := by linarith [h.eps_nonneg, h.q_pos]
  rw [div_mul_eq_mul_div, Params.factor, div_le_div_iff₀ hpos h.q_pos]
  linarith [h.eps_nonneg, h.q_pos]

theorem divisor_ge {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    1 / 2 ≤ p.divisor v := by
  have hv2 : v ^ 2 ≤ 4 := by nlinarith
  have ht : p.θ * (1 - p.θ) ≤ 1 / 8 := by nlinarith [h.theta_le]
  unfold Params.divisor
  linarith [mul_le_mul ht hv2 (sq_nonneg v) (by norm_num : (0:ℝ) ≤ 1/8)]

theorem divisor_le (v : ℝ) : p.divisor v ≤ 1 := by
  have ht : 0 ≤ 1 - p.θ := by linarith [h.theta_le]
  exact sub_le_self _ (mul_nonneg (mul_nonneg h.theta_pos.le ht) (sq_nonneg v))

theorem stay_cost {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 2) :
    (1 / p.divisor v) * (1 + 6 * p.θ) ≤ p.factor := by
  have hD := h.divisor_ge hv hv'
  apply le_trans _ h.factor_ge
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < p.divisor v)]
  linarith [h.theta_le]

/-- The margin when the downward step is unavailable. -/
theorem eps_large {v : ℝ} (hlarge : p.q / 3 < v) :
    p.ε ≤ 3 * p.θ * v / 100 := by
  linarith [h.eps_small, mul_lt_mul_of_pos_left hlarge h.theta_pos]

/-- If neither normalized adjacent move works, this is the coefficient
on the correlation of the lowered raised test. -/
theorem adjacent_bound {j : ℕ} {v : ℝ} (hlarge : p.q / 3 < v)
    (fail : p.ratio j / (1 + p.g) < v) :
    (1 + p.g) * p.ratio (j + 1) * (v + p.ε) ≤
      (1 - 3 * p.θ / 2) * v ^ 2 := by
  have hv : 0 < v := by linarith [h.q_pos]
  have he := h.eps_nonneg
  have ht := h.theta_pos
  have hg := h.g_pos
  have hd : 0 ≤ 1 - 2 * p.θ := by linarith [h.theta_le]
  rw [div_lt_iff₀ (by linarith : 0 < 1 + p.g)] at fail
  have hm : (1 + p.g) * (v + p.ε) ≤ (1 + p.θ / 10) * v := by
    linarith [mul_le_mul_of_nonneg_right h.g_le he,
      mul_le_mul_of_nonneg_right h.g_small hv.le, h.eps_large hlarge]
  have hn : (1 + p.g) * (1 + p.θ / 10) ≤ 1 + p.θ / 2 := by
    linarith [mul_le_mul_of_nonneg_right h.g_le ht.le, h.g_small]
  have hb : (1 - 2 * p.θ) * (1 + p.θ / 2) ≤ 1 - 3 * p.θ / 2 := by
    nlinarith [sq_nonneg p.θ]
  rw [Params.ratio_succ]
  calc
    _ ≤ (1 + p.g) * ((1 - 2 * p.θ) * (v * (1 + p.g))) * (v + p.ε) := by
      gcongr
    _ = (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.g) * (v + p.ε)) := by ring
    _ ≤ (1 - 2 * p.θ) * v * (1 + p.g) * ((1 + p.θ / 10) * v) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = (1 - 2 * p.θ) * ((1 + p.g) * (1 + p.θ / 10)) * v ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hn hd).trans hb) (sq_nonneg _)

/-- The norm after subtracting θ times the correction fits the new denominator. -/
theorem stay_square {a v c r b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hlarge : p.q / 3 < v) (e : RaiseBound p.ε v c r b) :
    a ^ 2 - 2 * p.θ * r + p.θ ^ 2 * b ^ 2 ≤ p.divisor v ^ 2 := by
  have ht := h.theta_pos
  have hv : 0 < v := by linarith [h.q_pos]
  have he : p.ε ≤ p.θ * v := by linarith [h.eps_large hlarge, mul_pos ht hv]
  have hsq : p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ h.eps_nonneg he _
  have hcoef : 2 * p.θ + p.θ ^ 2 ≤ 1 := by nlinarith [h.theta_le]
  have herr : (2 * p.θ + p.θ ^ 2) * p.ε ^ 2 ≤ p.θ ^ 2 * v ^ 2 :=
    (mul_le_of_le_one_left (sq_nonneg _) hcoef).trans hsq
  have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha ha'
  have hl := mul_le_mul_of_nonneg_left e.cross ht.le
  have hu := mul_le_mul_of_nonneg_left e.back (sq_nonneg p.θ)
  calc
    _ ≤ 1 - 2 * p.θ * (1 - p.θ) * v ^ 2 := by linarith only [ha2, hl, hu, herr]
    _ ≤ p.divisor v ^ 2 := by
      unfold Params.divisor
      linarith only [sq_nonneg (p.θ * (1 - p.θ) * v ^ 2)]

/-- Normalization of the same-level correction increases the score by 1+g. -/
theorem stay_gain {v : ℝ} (hlarge : p.q / 3 < v) :
    (1 + p.g) * p.divisor v ≤ 1 - p.θ * ((1 - 3 * p.θ / 2) * v ^ 2) := by
  have hv : 0 < v := by linarith [h.q_pos]
  have hv2 : p.q ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 3 * v - p.q by linarith) (show 0 ≤ 3 * v + p.q by
      linarith [h.q_pos])]
  have hg : p.g ≤ p.θ ^ 2 * v ^ 2 / 2 := by
    unfold Params.g
    linarith [mul_le_mul_of_nonneg_left hv2 (sq_nonneg p.θ),
      mul_nonneg (sq_nonneg p.θ) (sq_nonneg v)]
  have h₁ : p.g * p.divisor v ≤ p.g := mul_le_of_le_one_right h.g_pos.le (h.divisor_le _)
  rw [add_mul, one_mul]
  apply le_trans (add_le_add_right h₁ _)
  unfold Params.divisor
  linarith only [hg]

end Regular
end Chowla.Levels

