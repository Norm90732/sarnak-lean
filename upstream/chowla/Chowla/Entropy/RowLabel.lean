module

public import Chowla.Entropy.Overlap
public import Mathlib.Analysis.Real.Sqrt

/-! # Information estimates at the prime-row scale

Here `m` counts the rows, `A` caps the normalized overlap of two distinct
rows, `D` bounds individual message entropies, and `1 + χ` bounds the
density of the initial joint residue law. No lower density bound is needed.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

/-- The entropy penalty in Appendix A.4. -/
def rowPenalty (m A : ℝ) : ℝ := (Real.sqrt (m * A))⁻¹

/-- The common error parameter in the row estimates. -/
def rowError (m A D χ : ℝ) : ℝ := D * Real.sqrt (A / m) + χ

section Constants

variable {m A D χ C : ℝ}

lemma rowPenalty_pos (hm : 1 ≤ m) (hA : 1 ≤ A) : 0 < rowPenalty m A := by
  unfold rowPenalty
  positivity

lemma sqrt_overlap_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    Real.sqrt (m * A) / m = Real.sqrt (A / m) := by
  have hm' : 0 < m := by linarith
  have hA' : 0 < A := by linarith
  rw [Real.sqrt_mul hm'.le, Real.sqrt_div hA'.le, div_eq_div_iff hm'.ne' (by positivity)]
  rw [mul_right_comm, Real.mul_self_sqrt hm'.le, mul_comm]

lemma scaled_rowPenalty_eq (hm : 1 ≤ m) (hA : 1 ≤ A) :
    A * rowPenalty m A = Real.sqrt (A / m) := by
  rw [← sqrt_overlap_eq hm hA, rowPenalty, ← div_eq_mul_inv,
    div_eq_div_iff (by positivity) (by positivity), Real.mul_self_sqrt (by positivity), mul_comm]

lemma scaled_rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) :
    A * (rowPenalty m A * D) ≤ rowError m A D χ := by
  rw [← mul_assoc, scaled_rowPenalty_eq hm hA, mul_comm]
  exact le_add_of_nonneg_right hχ

lemma rowPenalty_le (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ) :
    rowPenalty m A * D ≤ rowError m A D χ :=
  (le_mul_of_one_le_left (mul_nonneg (rowPenalty_pos hm hA).le hD) hA).trans
    (scaled_rowPenalty_le hm hA hχ)

lemma inv_le_rowError (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D) (hχ : 0 ≤ χ) :
    m⁻¹ ≤ rowError m A D χ := by
  have hs : 1 ≤ Real.sqrt (m * A) := Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le hm hA)
  calc
    _ ≤ Real.sqrt (m * A) / m := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hs (by linarith)
    _ = Real.sqrt (A / m) := sqrt_overlap_eq hm hA
    _ ≤ D * Real.sqrt (A / m) := le_mul_of_one_le_left (Real.sqrt_nonneg _) hD
    _ ≤ _ := le_add_of_nonneg_right hχ

lemma row_deficit_constant (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C) :
    C / m * (Real.log (1 + χ) + D / rowPenalty m A) ≤ C * rowError m A D χ := by
  have hm' : 0 < m := by linarith
  have hlog : Real.log (1 + χ) ≤ χ := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + χ by linarith)]
  have hlog' : Real.log (1 + χ) / m ≤ χ :=
    (div_le_iff₀ hm').mpr (hlog.trans (le_mul_of_one_le_right hχ hm))
  rw [rowPenalty, div_inv_eq_mul, rowError, ← sqrt_overlap_eq hm hA]
  calc
    _ = C * (D * (Real.sqrt (m * A) / m) + Real.log (1 + χ) / m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog') hC

end Constants

section Rows

variable {Ω I R : Type*} [Fintype Ω] [Fintype I] [DecidableEq R]
  {M : I → Type*} [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)]
  {p : Ω → ℝ} {G : Ω → R} {Y : ∀ i, Ω → M i} {w : I → ℝ} {m A D χ C : ℝ}

/-- A single partition works for all tests of bounded conditional entropy,
including tests chosen as a function of that partition. -/
lemma IsMinLabel.row_test_bound {S : Type*} [DecidableEq S] [Fintype S]
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 0 ≤ D) (hχ : 0 ≤ χ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|)^2) ≤ 2 * rowError m A D χ :=
  (hG.pinsker_bound hp hw (rowPenalty_pos hm hA).le hZ).trans
    (mul_le_mul_of_nonneg_left (rowPenalty_le hm hA hD hχ) (by norm_num))

/-- The overlap factor multiplies the information cost only once. -/
lemma IsMinLabel.row_overlap_bound
    (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hY : ∀ i, entropy p (Y i) ≤ D)
    {K : ∀ i j, Ω → M i × M j → ℝ}
    (hK : ∀ i j x z, 0 ≤ K i j x z) (hKA : ∀ i j x z, K i j x z ≤ A) :
    (∑ j, w j * ∑ i, w i * pairDiff p G (Y i) (Y j) (K i j))^2 ≤
      (∑ j, w j * ∑ i, w i * pairMass p G (Y i) (Y j) (K i j)) *
        (2 * rowError m A D χ) := by
  refine (hG.overlap_bound hp hw hw1 (rowPenalty_pos hm hA).le hY (by linarith) hK hKA).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j _ => mul_nonneg (hw j)
    (sum_nonneg fun i _ => mul_nonneg (hw i) (pairMass_nonneg hp (hK i j))))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (scaled_rowPenalty_le hm hA hχ) (by norm_num)

variable [DecidableEq I] {B : I → Type*} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {X : ∀ i, Ω → B i}

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_deficit_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * deficit p G (X i)) ≤ C * rowError m A D χ :=
  (hG.deficit_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (row_deficit_constant hm hA hχ hC)

omit [∀ i, Fintype (M i)] in
lemma IsMinLabel.row_uniform_bound (hG : IsMinLabel p Y w (rowPenalty m A) G)
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    (∑ i, w i * ∑ x, p x * (∑ b, |prob p G (X i) x b - uniformLaw (B i) b|)^2) ≤
      2 * (C * rowError m A D χ) :=
  (hG.uniform_bound hp hp1 hw hw1 hwC (by positivity) (rowPenalty_pos hm hA) hY hc).trans
    (mul_le_mul_of_nonneg_left (row_deficit_constant hm hA hχ hC) (by norm_num))

/-- The finite entropy part of Appendix A.4, with explicit constants. -/
theorem exists_row_label
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hwC : ∀ i, w i ≤ C / m)
    (hm : 1 ≤ m) (hA : 1 ≤ A) (hχ : 0 ≤ χ) (hC : 0 ≤ C)
    (hY : ∀ i, entropy p (Y i) ≤ D)
    (hc : ∀ b, atom p (fun x i => X i x) b ≤ (1 + χ) / Fintype.card (∀ i, B i)) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w (rowPenalty m A) G ∧
      entropy p G ≤ D / rowPenalty m A ∧
      (∑ i, w i * ∑ x, p x * kl (prob p G (X i) x) (uniformLaw (B i))) ≤ C * rowError m A D χ ∧
      A * (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ rowError m A D χ := by
  obtain ⟨G, hG⟩ := exists_minLabel p Y w (rowPenalty m A)
  have hθ := rowPenalty_pos hm hA
  refine ⟨G, hG, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hθ, mul_comm]
    exact hG.entropy_bound hp hw hw1 hY
  · simp_rw [← deficit_eq_sum_kl hp]
    exact hG.row_deficit_bound hp hp1 hw hw1 hwC hm hA hχ hC hY hc
  · exact (mul_le_mul_of_nonneg_left (hG.pair_bound hp hw hw1 hθ.le hY)
      (by linarith : 0 ≤ A)).trans (scaled_rowPenalty_le hm hA hχ)

end Rows
end Chowla.Entropy

