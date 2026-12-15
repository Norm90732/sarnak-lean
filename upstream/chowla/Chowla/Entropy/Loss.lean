module

public import Chowla.Entropy.RowLabel

/-! # Loss of mass under a change of marginals

For masses `a,b`, the loss is the fraction of `a` removed when retaining
their common part. Its second moment under the initial distribution is
controlled by relative entropy. This allows direct Cauchy–Schwarz against
an overlap bound without a decomposition into good and bad residues.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

/-- Fractional loss of mass, zero when the initial mass vanishes. -/
def loss (a b : ℝ) : ℝ := max (a - b) 0 / a

section Real

variable {a b c d μ r s t u : ℝ}

lemma loss_nonneg (ha : 0 ≤ a) (b : ℝ) : 0 ≤ loss a b :=
  div_nonneg (le_max_right ..) ha

lemma loss_le_one (ha : 0 ≤ a) (hb : 0 ≤ b) : loss a b ≤ 1 := by
  rcases ha.eq_or_lt with h | h
  · simp [loss, ← h]
  exact (div_le_one h).mpr (max_le (sub_le_self _ hb) ha)

lemma mul_loss (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b = max (a - b) 0 := by
  rcases ha.eq_or_lt with h | h
  · simp [← h, max_eq_right (neg_nonpos.mpr hb)]
  exact mul_div_cancel₀ _ h.ne'

lemma mul_loss_le_abs (ha : 0 ≤ a) (hb : 0 ≤ b) : a * loss a b ≤ |a - b| := by
  rw [mul_loss ha hb]
  exact max_le (le_abs_self _) (abs_nonneg _)

lemma retain_le (ha : 0 ≤ a) (hb : 0 ≤ b) : a * (1 - loss a b) ≤ b := by
  rw [mul_sub, mul_one, mul_loss ha hb]
  linarith [le_max_left (a - b) 0]

lemma mul_loss_sq_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a → 0 < b) :
    a * loss a b ^ 2 ≤ 2 * klTerm a b := by
  have hk := klTerm_nonneg ha hb hs
  rcases le_or_gt a b with h | h
  · simp [loss, max_eq_right (sub_nonpos.mpr h), hk]
  have ha' : 0 < a := hb.trans_lt h
  have h' : 2 / 3 * (a + 2 * b) ≤ a * 2 := by linarith
  apply le_of_mul_le_mul_left _ ha'
  rw [← mul_assoc, ← sq, ← mul_pow, mul_loss ha hb, max_eq_left (sub_nonneg.mpr h.le),
    ← mul_assoc]
  exact (sq_sub_le_klTerm ha hb hs).trans (mul_le_mul_of_nonneg_right h' hk)

/-- A bound in terms of two one-sided losses of the marginals. -/
lemma product_loss_le (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hc : a * (1 - r) ≤ c) (hd : b * (1 - s) ≤ d) :
    a * b - c * d ≤ a * b * (r + s) := by
  have ha' := mul_nonneg ha (sub_nonneg.mpr hr1)
  have hb' := mul_nonneg hb (sub_nonneg.mpr hs1)
  have h := mul_le_mul hc hd hb' (ha'.trans hc)
  linarith [mul_nonneg (mul_nonneg ha hb) (mul_nonneg hr hs)]

/-- The product of the actual conditional marginals is only an intermediate
law. The final estimate integrates the loss against the actual joint law
and the auxiliary product law. -/
lemma abs_sub_product_le_loss (hμ : 0 ≤ μ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hac : a * (1 - r) ≤ c) (hbd : b * (1 - s) ≤ d)
    (hca : c * (1 - t) ≤ a) (hdb : d * (1 - u) ≤ b) :
    |μ - c * d| ≤ |μ - a * b| + μ * (r + s) + c * d * (t + u) := by
  have h := product_loss_le ha hb hr hr1 hs hs1 hac hbd
  have h' := product_loss_le hc hd ht ht1 hu hu1 hca hdb
  have h₁ : |1 - (r + s)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : (μ - a * b) * (1 - (r + s)) ≤ |μ - a * b| := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h₁
  apply abs_le.mpr
  constructor
  · linarith [le_abs_self (μ - a*b), neg_le_abs (μ - a*b), mul_nonneg hμ (add_nonneg hr hs)]
  · linarith [mul_nonneg (mul_nonneg hc hd) (add_nonneg ht hu)]

/-- A weighted Pinsker estimate with a first moment for just the initial law. -/
lemma discrepancy_le {δ M ε : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (h : δ ^ 2 ≤ (2 * M + δ) * (2 * ε)) :
    δ ≤ 2 * ε + 2 * Real.sqrt (M * ε) := by
  rcases le_or_gt δ (2 * ε) with hd | hd
  · exact hd.trans (le_add_of_nonneg_right (by positivity))
  have h' : (δ - 2 * ε)^2 ≤ (2 * Real.sqrt (M * ε))^2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hM hε)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd.le) hε]
  have h'' := (Real.le_sqrt_of_sq_le h')
  rw [Real.sqrt_sq (by positivity)] at h''
  linarith

end Real

section Laws

variable {I : Type*} [Fintype I] {u v : I → ℝ}

lemma loss_sq_le_kl (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hu1 : ∑ i, u i = 1) (hv1 : ∑ i, v i = 1) (hs : ∀ i, 0 < u i → 0 < v i) :
    (∑ i, u i * loss (u i) (v i)^2) ≤ 2 * kl u v := by
  rw [← sum_klTerm_eq_kl hu1 hv1, mul_sum]
  exact sum_le_sum fun i _ => mul_loss_sq_le (hu i) (hv i) (hs i)

lemma law_mass_le {K : I → ℝ} (hK : ∀ i, 0 ≤ K i) :
    weightedMass K u v ≤ 2 * (∑ i, u i * K i) + weightedDiff K u v := by
  unfold weightedMass weightedDiff
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (neg_le_abs (u i - v i)) (hK i)
  linarith

end Laws

end Chowla.Entropy

