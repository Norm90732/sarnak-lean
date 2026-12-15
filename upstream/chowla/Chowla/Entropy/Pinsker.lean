module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! # Pinsker's inequality for finite distributions

We prove the sharp constant by a scalar quadratic lower bound on the
Kullback–Leibler integrand, followed by a single Cauchy–Schwarz inequality.
The convention at zero mass is literal multiplication by zero.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace Chowla.Entropy

/-- Relative entropy for finite distributions, used under absolute continuity. -/
def kl {M : Type*} [Fintype M] (u v : M → ℝ) : ℝ :=
  ∑ m, u m * (log (u m) - log (v m))

/-- Corrected summand. Its sum agrees with relative entropy for equal total masses. -/
def klTerm (x y : ℝ) : ℝ := x * (log x - log y) - x + y

private lemma mul_log_lower {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) ≤ (x + 1) * log x := by
  have h := Real.le_log_one_add_of_nonneg (sub_nonneg.mpr hx)
  rw [show 1 + (x - 1) = x by ring, show x - 1 + 2 = x + 1 by ring,
    div_le_iff₀ (by linarith), mul_comm (log x)] at h
  exact h

private lemma mul_log_upper {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (x + 1) * log x ≤ 2 * (x - 1) := by
  have h := mul_log_lower (one_le_inv₀ hx |>.mpr hx')
  rw [log_inv] at h
  field_simp at h
  linarith

private def rem (x : ℝ) : ℝ :=
  2 * (x + 2) * (x * log x - x + 1) - 3 * (x - 1) ^ 2

private def slope (x : ℝ) : ℝ :=
  4 * ((x + 1) * log x - 2 * (x - 1))

private lemma hasDerivAt_rem {x : ℝ} (hx : 0 < x) : HasDerivAt rem (slope x) x := by
  have h1 := ((hasDerivAt_id' x).add_const 2).const_mul 2
  have h2 := ((Real.hasDerivAt_mul_log hx.ne').sub (hasDerivAt_id' x)).add_const 1
  have h3 := (((hasDerivAt_id' x).sub_const 1).pow 2).const_mul 3
  unfold rem slope
  convert (h1.mul h2).sub h3 using 1
  simp only [Pi.sub_apply]
  ring

private lemma rem_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ rem x := by
  have hone : rem 1 = 0 := by norm_num [rem]
  rw [← hone]
  rcases le_total x 1 with h | h
  · have hD : ∀ t ∈ Set.Icc x 1, 0 < t := fun t ht => hx.trans_le ht.1
    have hm : AntitoneOn rem (Set.Icc x 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := slope) (convex_Icc x 1)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc x 1 := interior_subset ht
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr
        (mul_log_upper (hD t ht') ht'.2))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h
  · have hD : ∀ t ∈ Set.Icc 1 x, 0 < t := fun t ht => zero_lt_one.trans_le ht.1
    have hm : MonotoneOn rem (Set.Icc 1 x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := slope) (convex_Icc 1 x)
        (fun t ht => (hasDerivAt_rem (hD t ht)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_rem (hD t (interior_subset ht))).hasDerivWithinAt) ?_
      intro t ht
      have ht' : t ∈ Set.Icc 1 x := interior_subset ht
      exact mul_nonneg (by norm_num) (sub_nonneg.mpr (mul_log_lower ht'.1))
    exact hm (Set.left_mem_Icc.mpr h) (Set.right_mem_Icc.mpr h) h

/-- The scalar inequality giving the constant two in Pinsker's inequality. -/
lemma sq_sub_le_klTerm {x y : ℝ} (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) :
    (x - y)^2 ≤ (2 / 3 * (x + 2*y)) * klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simp only [klTerm, zero_mul, sub_zero, zero_add]
    nlinarith [sq_nonneg y]
  have hy' := hs hx
  have h := rem_nonneg (div_pos hx hy')
  unfold rem at h
  rw [log_div hx.ne' hy'.ne'] at h
  field_simp at h
  unfold klTerm
  linarith

lemma klTerm_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hs : 0 < x → 0 < y) : 0 ≤ klTerm x y := by
  rcases hx.eq_or_lt with rfl | hx
  · simpa [klTerm] using hy
  exact nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (sq_sub_le_klTerm hx.le hy hs)) (by positivity)

variable {M : Type*} [Fintype M] {u v f : M → ℝ}

lemma sum_klTerm_eq_kl (hu : ∑ i, u i = 1) (hv : ∑ i, v i = 1) :
    ∑ i, klTerm (u i) (v i) = kl u v := by
  simp only [klTerm, kl, sum_add_distrib, sum_sub_distrib, hu, hv, sub_add_cancel]

lemma kl_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) : 0 ≤ kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1]
  exact sum_nonneg fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)

/-- Pinsker's inequality with the unhalved sum of absolute differences. -/
lemma pinsker (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, |u i - v i|)^2 ≤ 2 * kl u v := by
  have he : (∑ i, 2 / 3 * (u i + 2 * v i)) = 2 := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum, hu1, hv1]
    norm_num
  rw [← sum_klTerm_eq_kl hu1 hv1]
  calc
    _ ≤ (∑ i, 2 / 3 * (u i + 2 * v i)) * ∑ i, klTerm (u i) (v i) := by
      refine sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun i _ => mul_nonneg (by norm_num) (add_nonneg (hu i)
          (mul_nonneg (by norm_num) (hv i))))
        (fun i _ => klTerm_nonneg (hu i) (hv i) (hs i)) ?_
      intro i _
      rw [sq_abs]
      exact sq_sub_le_klTerm (hu i) (hv i) (hs i)
    _ = _ := by rw [he]

/-- Pinsker's inequality applied to a bounded real observable. -/
lemma pinsker_test (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1)
    (hs : ∀ i, 0 < u i → 0 < v i) (hf : ∀ i, |f i| ≤ 1) :
    ((∑ i, u i * f i) - ∑ i, v i * f i)^2 ≤ 2 * kl u v := by
  refine le_trans ?_ (pinsker hu hv hu1 hv1 hs)
  rw [← sum_sub_distrib, ← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs _ _).trans ?_) 2
  exact sum_le_sum fun i _ => by
    rw [← sub_mul, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf i)

end Chowla.Entropy
