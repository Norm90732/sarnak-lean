module

public import Chowla.Entropy.RowModel

/-! # Comparison with an independent test and with the conditional product law -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)] {F : Model Ω I M B} {G : Ω → R}

section Test

variable [Fintype S] [DecidableEq S]

/-- Mean ℓ¹ cost of replacing the joint row and test distribution by an
independent uniform-residue row and the conditional test marginal. -/
def testCost (F : Model Ω I M B) (G : Ω → R) (Z : Ω → S) : ℝ :=
  avg F.w fun i => avg F.p fun x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.aux G i x) (prob F.p G Z x) z|

lemma Hyp.test_bound (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ Real.sqrt (2 * F.ε) + Real.sqrt (2 * (F.C * F.ε)) := by
  let f := fun i x => ∑ z, |prob F.p G (joint (F.Y i) Z) x z -
    productLaw (F.law G i x) (prob F.p G Z x) z|
  have hf : avg F.w (fun i => avg F.p (f i)) ≤ Real.sqrt (2 * F.ε) := by
    apply Real.le_sqrt_of_sq_le
    exact (avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 f).trans
      (hG.row_test_bound h.hp h.hw h.hm h.hA (zero_le_one.trans h.hD) h.hχ hZ)
  refine le_trans ?_ (add_le_add hf (h.resCost_mean hG))
  rw [← avg_add]
  refine avg_mono h.hw fun i => ?_
  rw [← avg_add]
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  apply mul_le_mul_of_nonneg_left _ hx.le
  calc
    _ ≤ ∑ z, (|prob F.p G (joint (F.Y i) Z) x z -
            productLaw (F.law G i x) (prob F.p G Z x) z| +
          |productLaw (F.law G i x) (prob F.p G Z x) z -
            productLaw (F.aux G i x) (prob F.p G Z x) z|) :=
      sum_le_sum fun _ _ => abs_sub_le ..
    _ = _ := by
      rw [sum_add_distrib]
      congr 1
      rw [Fintype.sum_prod_type]
      simp only [productLaw, ← sub_mul, abs_mul, abs_of_nonneg (prob_nonneg h.hp x _),
        ← mul_sum, sum_prob_eq_one h.hp hx, mul_one]
      unfold aux law
      rw [replaceLaw_cost (prob_nonneg h.hp x) (h.hd i), atom_prob]
      rfl

end Test

/-- Bound the first moment term in weighted Pinsker by its actual marginal
and the same discrepancy we seek to bound. -/
lemma Hyp.mass_bound (h : F.Hyp) (G : Ω → R) :
    avg F.w (fun j => avg F.w (fun i =>
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j))) ≤
      2 * Real.sqrt F.H + F.delta G := by
  have hpair (i j : I) :
      pairMass F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) ≤
        2 * avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) +
          pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j) := by
    have hactual :
        avg F.p (fun x => avg (F.actual G i j x) (F.K i j)) =
          avg F.p (fun x => F.L j i (F.X j x) (F.X i x)) := by
      unfold actual
      rw [avg_prob (F := fun _ => F.K i j) h.hp (fun _ _ _ => rfl)]
      exact avg_congr fun x => h.hsymm i j _ _
    rw [← hactual, ← mul_avg]
    unfold pairMass pairDiff
    simp only [avg, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (law_mass_le (K := F.K i j) (fun z => h.hL i j _ _)) (h.hp x)
  refine le_trans (avg_mono h.hw fun j => avg_mono h.hw fun i => hpair i j) ?_
  simp only [avg_add, mul_avg, delta]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) le_rfl
  refine le_trans (le_of_eq ?_) h.first
  exact avg_congr fun j => avg_swap F.w F.p (fun i x => F.L j i (F.X j x) (F.X i x))

/-- Total variation with the full overlap weight, without excluding any residues. -/
lemma Hyp.delta_bound (h : F.Hyp) (hG : F.Min G) :
    F.delta G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) := by
  refine discrepancy_le (Real.sqrt_nonneg _) h.ε_nonneg ?_
  have hb := hG.row_overlap_bound (K := fun i j _ => F.K i j) h.hp h.hw h.hw1
    h.hm h.hA h.hχ h.hY (fun i j _ _ => h.hL i j _ _) (fun i j _ _ => h.hLA i j _ _)
  exact hb.trans (mul_le_mul_of_nonneg_right (h.mass_bound G)
    (mul_nonneg (by norm_num) h.ε_nonneg))

end Chowla.Entropy.Row.Model

