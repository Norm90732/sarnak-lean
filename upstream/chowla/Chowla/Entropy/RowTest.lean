module

public import Chowla.Entropy.PairLaw
public import Chowla.Entropy.ComplexAverage
public import Mathlib.Data.Fintype.Sets

/-! # Pairing row mixtures against a test chosen after conditioning -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row.Model

variable {Ω I R S : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R} {N : ℕ} {E : ℝ}

/-- Mixture formed from the observed messages. -/
def observed (F : Model Ω I M B) (V : ∀ i, M i → Fin N → ℂ) (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => V i (F.Y i x) n

/-- Conditional auxiliary mean of one row. -/
def meanRow (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (i : I) (x : Ω) (n : Fin N) : ℂ :=
  cav (F.aux G i x) fun y => V i y n

/-- Mixture of the auxiliary means. -/
def predicted (F : Model Ω I M B) (G : Ω → R) (V : ∀ i, M i → Fin N → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav F.w fun i => F.meanRow G V i x n

omit [Fintype I] [DecidableEq I] in
lemma aux_eq_of_eq (F : Model Ω I M B) {x y : Ω} (h : G x = G y) (i : I) :
    F.aux G i x = F.aux G i y := by
  unfold aux law
  rw [prob_eq_of_eq (p := F.p) (A := F.Y i) h]

namespace Hyp

section Finite

variable [Fintype S] [DecidableEq S]

lemma test_identity (h : F.Hyp) (G : Ω → R) (Z : Ω → S) (i : I) (f : M i × S → ℂ) :
    cav F.p (fun x => f (F.Y i x, Z x) - cav (F.aux G i x) (fun y => f (y, Z x))) =
      cav F.p (fun x => cav (prob F.p G (joint (F.Y i) Z) x) f -
        cav (productLaw (F.aux G i x) (prob F.p G Z x)) f) := by
  let g := fun x z => cav (F.aux G i x) (fun y => f (y,z))
  have hg : ∀ x y, G x = G y → g x = g y := by
    intro x y hxy
    unfold g
    rw [F.aux_eq_of_eq hxy]
  rw [cav_sub, cav_sub, cav_prob (F := fun _ => f) h.hp (fun _ _ _ => rfl)]
  apply congrArg (fun c => cav F.p (fun x => f (F.Y i x, Z x)) - c)
  refine (cav_prob (A := Z) h.hp hg).symm.trans ?_
  exact cav_congr fun x => by
    rw [cav_productLaw, cav_swap]

/-- Comparison of a row and a bounded test, integrated over all rows. -/
lemma test_change (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D)
    (f : ∀ i, M i × S → ℂ) (hE : 0 ≤ E) (hf : ∀ i z, ‖f i z‖ ≤ E) :
    ‖cav F.w (fun i => cav F.p (fun x => f i (F.Y i x, Z x) -
      cav (F.aux G i x) (fun y => f i (y, Z x))))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.testCost_le hG hZ) hE)
  rw [testCost, ← mul_avg]
  refine (norm_cav_le_avg h.hw _).trans (avg_mono h.hw fun i => ?_)
  rw [h.test_identity, ← mul_avg]
  refine (norm_cav_le_avg h.hp _).trans (avg_mono h.hp fun x => ?_)
  exact norm_cav_change_le _ _ (hf i)

end Finite

/-- Only the observed values of a test word enter its entropy. Its ambient
complex alphabet may be infinite. -/
theorem block_test (h : F.Hyp) (hG : F.Min G)
    (V : ∀ i, M i → Fin N → ℂ) {Z : Ω → Fin N → ℂ} (hZ : ent F.p G Z ≤ F.D)
    (hE : 0 ≤ E) (hV : ∀ i y x, ‖pair (V i y) (Z x)‖ ≤ E) :
    ‖cav F.p (fun x => pair (F.observed V x - F.predicted G V x) (Z x))‖ ≤
        E * (testFactor F.C * Real.sqrt F.ε) := by
  let Z' := Set.rangeFactorization Z
  have hZ' : ent F.p G Z' ≤ F.D := by
    rw [ent_congr_letter (A := Z') (B := Z) (fun x y => by simp [Z'])]
    exact hZ
  let f := fun i (z : M i × Set.range Z) => pair (V i z.1) z.2.val
  have hf : ∀ i z, ‖f i z‖ ≤ E := by
    intro i z
    obtain ⟨x, hx⟩ := z.2.property
    unfold f
    rw [← hx]
    exact hV i z.1 x
  refine le_trans (le_of_eq (congrArg norm ?_)) (h.test_change hG hZ' f hE hf)
  rw [cav_swap F.w F.p]
  refine cav_congr fun x => ?_
  rw [pair_sub, cav_sub]
  congr 1
  · exact pair_cav_left F.w (fun i => V i (F.Y i x)) (Z x)
  · exact (pair_cav_left F.w (fun i => F.meanRow G V i x) (Z x)).trans
      (cav_congr fun i => pair_cav_left (F.aux G i x) (V i) (Z x))

end Hyp
end Chowla.Entropy.Row.Model

