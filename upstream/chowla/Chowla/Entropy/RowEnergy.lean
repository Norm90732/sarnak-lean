module

public import Chowla.Entropy.RowTest

/-! # Recovering the energy of the conditional mean from distinct rows -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Pair test supported on distinct indices. -/
def distinctPair (V : ∀ i, M i → Fin N → ℂ) (i j : I) (z : M i × M j) : ℂ :=
  if i = j then 0 else pair (V i z.1) (V j z.2)

/-- The actual off-diagonal sum of the expected pairings. -/
def offDiag (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    distinctPair V i j (F.Y i x, F.Y j x)

/-- The corresponding off-diagonal sum in the auxiliary experiment. -/
def auxOffDiag (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x)

omit [Fintype I] in
lemma independent_pair (F : Model Ω I M B) (G : Ω → R)
    (V : ∀ i, M i → Fin N → ℂ) (i j : I) (x : Ω) :
    cav (F.independent G i j x) (distinctPair V i j) =
      if i = j then 0 else pair (F.meanRow G V i x) (F.meanRow G V j x) := by
  by_cases hij : i = j
  · simp [distinctPair, hij, cav]
  unfold distinctPair
  simp only [ite_eq_right hij]
  exact pair_productLaw (F.aux G i x) (F.aux G j x) (V i) (V j)

omit [DecidableEq I] in
lemma full_energy (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) :
    (avg F.p (fun x => energy (F.predicted G V x)) : ℂ) =
      cav F.w (fun j => cav F.w (fun i => cav F.p (fun x =>
        pair (F.meanRow G V i x) (F.meanRow G V j x)))) := by
  rw [← cav_ofReal]
  simp_rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [← pair_self]
  refine (pair_cav_right (F.predicted G V x) F.w (fun j => F.meanRow G V j x)).trans ?_
  exact cav_congr fun j => pair_cav_left F.w (fun i => F.meanRow G V i x) (F.meanRow G V j x)

namespace Hyp

lemma pair_change (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z) :
    ‖F.offDiag V - F.auxOffDiag G V‖ ≤ E * (pairFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.pairCost_le hG) hE)
  rw [offDiag, auxOffDiag, pairCost, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  have hact :
      cav F.p (fun x => distinctPair V i j (F.Y i x, F.Y j x)) =
      cav F.p (fun x => cav (F.actual G i j x) (distinctPair V i j)) :=
    (cav_prob (G := G) (A := joint (F.Y i) (F.Y j)) (F := fun _ => distinctPair V i j)
      h.hp (fun _ _ _ => rfl)).symm
  rw [hact, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  rw [← independent_pair F G V i j x]
  exact norm_cav_change_weighted _ _ (hV i j)

lemma diagonal_gap (h : F.Hyp) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.auxOffDiag G V‖ ≤
      (F.C / F.m) * E := by
  rw [full_energy, auxOffDiag, ← cav_sub]
  refine norm_cav_le h.hw h.hw1 fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg h.hw _).trans ?_
  refine le_trans (b := avg F.w (fun i => if i = j then E else 0)) ?_ ?_
  · refine avg_mono h.hw fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, cav_const h.hp1, sub_zero]
      exact norm_cav_le h.hp h.hp1 (hV j)
    · simp [hij]
  · simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (h.hwC j) hE

/-- Comparison of block energy with actual distinct-row pairings, including
the cost of restoring the diagonal of the conditional means. -/
theorem block_energy (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) (hE : 0 ≤ E)
    (hV : ∀ i j z, ‖distinctPair V i j z‖ ≤ E * F.K i j z)
    (hd : ∀ i x, ‖pair (F.meanRow G V i x) (F.meanRow G V i x)‖ ≤ E) :
    ‖(avg F.p (fun x => energy (F.predicted G V x)) : ℂ) - F.offDiag V‖ ≤
      E * ((pairFactor F.C + F.C) * Real.sqrt F.ε) := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hi : F.m⁻¹ ≤ Real.sqrt F.ε := (inv_le_rowError h.hm h.hA h.hD h.hχ).trans hε
  have h₁ := h.pair_change hG V hE hV
  rw [norm_sub_rev] at h₁
  rw [← sub_add_sub_cancel _ (F.auxOffDiag G V) (F.offDiag V)]
  refine (norm_add_le _ _).trans ((add_le_add (h.diagonal_gap G V hE hd) h₁).trans ?_)
  rw [div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hi h.hC) hE]

end Hyp
end Chowla.Entropy.Row.Model

