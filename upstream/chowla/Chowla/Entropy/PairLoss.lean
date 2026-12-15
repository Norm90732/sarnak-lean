module

public import Chowla.Entropy.RowCompare

/-! # Comparing a pair of rows under residue resampling -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

/-- Fraction of an actual message's mass removed on switching its residue law. -/
def outLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (F.residue G i x (F.b i y)) (uniformLaw (B i) (F.b i y))

/-- Fraction of an auxiliary message's mass newly added in the switch. -/
def inLoss (F : Model Ω I M B) (G : Ω → R) (i : I) (x : Ω) (y : M i) : ℝ :=
  loss (uniformLaw (B i) (F.b i y)) (F.residue G i x (F.b i y))

/-- Contribution to the loss in row `i` from its overlap with row `j`. -/
def incidentLoss (F : Model Ω I M B) (G : Ω → R) (i j : I) : ℝ :=
  avg F.p fun x => F.L i j (F.X i x) (F.X j x) * F.removed G i x

namespace Hyp

lemma retain_aux (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.law G i x y * (1 - F.outLoss G i x y) ≤ F.aux G i x y := by
  have ht := retain_replaceLaw (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma retain_law (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    F.aux G i x y * (1 - F.inLoss G i x y) ≤ F.law G i x y := by
  have ht := retain_replaceLaw_rev (b := F.b i) (d := F.d i)
    (prob_nonneg (A := F.Y i) (G := G) h.hp x) uniformLaw_nonneg y
  rw [atom_prob] at ht
  exact ht

lemma aux_nonneg (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (y : M i) :
    0 ≤ F.aux G i x y := replaceLaw_nonneg (prob_nonneg h.hp x) uniformLaw_nonneg y

lemma aux_sum (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) : (∑ y, F.aux G i x y) = 1 := by
  let := h.nonempty i
  rw [aux, sum_replaceLaw (h.hd i), sum_uniformLaw]

lemma pair_point (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (z : M i × M j) :
    |F.actual G i j x z - F.independent G i j x z| ≤
      |F.actual G i j x z - productLaw (F.law G i x) (F.law G j x) z| +
      F.actual G i j x z * (F.outLoss G i x z.1 + F.outLoss G j x z.2) +
      F.independent G i j x z * (F.inLoss G i x z.1 + F.inLoss G j x z.2) := by
  have hv (k : I) (y : M k) : 0 ≤ F.residue G k x (F.b k y) := prob_nonneg h.hp x _
  exact abs_sub_product_le_loss (prob_nonneg h.hp x z) (prob_nonneg h.hp x z.1)
    (prob_nonneg h.hp x z.2) (h.aux_nonneg G i x z.1) (h.aux_nonneg G j x z.2)
    (loss_nonneg (hv i z.1) _) (loss_le_one (hv i z.1) (uniformLaw_nonneg _))
    (loss_nonneg (hv j z.2) _) (loss_le_one (hv j z.2) (uniformLaw_nonneg _))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv i z.1))
    (loss_nonneg (uniformLaw_nonneg _) _) (loss_le_one (uniformLaw_nonneg _) (hv j z.2))
    (h.retain_aux G i x z.1) (h.retain_aux G j x z.2)
    (h.retain_law G i x z.1) (h.retain_law G j x z.2)

lemma pair_weighted (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x) ≤
      weightedDiff (F.K i j) (F.actual G i j x) (productLaw (F.law G i x) (F.law G j x)) +
      (avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1) +
       avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) +
      (avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) +
       avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2)) := by
  simp only [weightedDiff, avg, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hk : 0 ≤ F.K i j z := h.hL i j _ _
  linarith only [mul_le_mul_of_nonneg_left (h.pair_point G i j x z) hk]

lemma aux_mean (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) (y : M i) :
    avg (F.aux G j x) (fun z => F.K i j (y,z)) ≤ 3 := by
  unfold K aux
  rw [avg_replaceLaw (h.hd j) _ _ (F.L i j (F.b i y))]
  exact h.hmean i j _

lemma inLoss_mean (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    avg (F.aux G i x) (F.inLoss G i x) ≤ F.resCost G i x := by
  unfold aux inLoss
  rw [avg_replaceLaw (h.hd i) _ _
    (fun t => loss (uniformLaw (B i) t) (F.residue G i x t))]
  refine sum_le_sum fun t _ => ?_
  rw [abs_sub_comm]
  exact mul_loss_le_abs (uniformLaw_nonneg _) (prob_nonneg h.hp x _)

lemma aux_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G i x z.1) ≤
      3 * F.resCost G i x := by
  unfold independent
  rw [avg_productLaw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.inLoss_mean G i x) (by norm_num : (0 : ℝ) ≤ 3))
  rw [← mul_avg]
  refine avg_mono (h.aux_nonneg G i x) fun y => ?_
  rw [avg_mul _ (fun z => F.K i j (y,z)) (F.inLoss G i x y)]
  exact mul_le_mul_of_nonneg_right (h.aux_mean G i j x y) (loss_nonneg (uniformLaw_nonneg _) _)

lemma aux_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) (x : Ω) :
    avg (F.independent G i j x) (fun z => F.K i j z * F.inLoss G j x z.2) ≤
      3 * F.resCost G j x := by
  refine le_trans (le_of_eq ?_) (h.aux_loss_first G j i x)
  unfold independent
  rw [avg_productLaw, avg_productLaw, avg_swap]
  exact avg_congr fun y => avg_congr fun z =>
    congrArg (· * F.inLoss G j x y) (h.hsymm i j _ _)

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (M i)] [∀ i, Fintype (M i)] in
lemma outLoss_eq (G : Ω → R) (i : I) {x y : Ω} (hxy : G x = G y) :
    F.outLoss G i x = F.outLoss G i y := by
  unfold outLoss residue
  rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]

lemma actual_loss_first (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G i x z.1)) =
      F.incidentLoss G i j := by
  unfold actual
  rw [avg_prob h.hp]
  · rfl
  intro x y hxy
  rw [outLoss_eq G i hxy]

lemma actual_loss_second (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => avg (F.actual G i j x) (fun z => F.K i j z * F.outLoss G j x z.2)) =
      F.incidentLoss G j i := by
  unfold actual
  rw [avg_prob h.hp]
  · exact avg_congr fun x => congrArg (· * F.removed G j x) (h.hsymm i j _ _)
  intro x y hxy
  rw [outLoss_eq G j hxy]

/-- Cost of one pair under the two marginal changes. -/
lemma pair_bound (h : F.Hyp) (G : Ω → R) (i j : I) :
    avg F.p (fun x => weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)) ≤
      pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) +
      (F.incidentLoss G i j + F.incidentLoss G j i) +
      (3 * avg F.p (F.resCost G i) + 3 * avg F.p (F.resCost G j)) := by
  refine (avg_mono h.hp (h.pair_weighted G i j)).trans ?_
  simp only [avg_add, h.actual_loss_first, h.actual_loss_second]
  refine add_le_add le_rfl ?_
  rw [← mul_avg, ← mul_avg]
  exact add_le_add (avg_mono h.hp (h.aux_loss_first G i j)) (avg_mono h.hp (h.aux_loss_second G i j))

end Hyp
end Chowla.Entropy.Row.Model

