module

public import Chowla.Entropy.PairLoss

/-! # Simultaneous finite row comparisons

The full weighted ℓ¹ error of the off-diagonal pair law is bounded by a
constant times the square root of the row error. The constant depends only
on the bound for the weights. The same partition works for any test word
of bounded conditional entropy.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

/-- Constant for the comparison with one test. -/
def testFactor (C : ℝ) : ℝ := Real.sqrt 2 + Real.sqrt (2 * C)

/-- Constant for the comparison of pairs, where the second moment bound
for the total overlap of a row is `2 * (9 + C * 3)`. -/
def pairFactor (C : ℝ) : ℝ :=
  2 + 2 * Real.sqrt (Real.sqrt (2 * (9 + C * 3))) +
  2 * Real.sqrt (2 * (9 + C * 3) * (2 * C)) + 6 * Real.sqrt (2 * C)

namespace Model

variable {Ω I R : Type*} {M B : I → Type*}
  [Fintype Ω] [Fintype I] [DecidableEq I] [DecidableEq R]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  {F : Model Ω I M B} {G : Ω → R}

omit [DecidableEq I] [∀ i, Fintype (M i)] [∀ i, DecidableEq (M i)] in
lemma incidentLoss_sum (F : Model Ω I M B) (G : Ω → R) :
    avg F.w (fun i => avg F.w (F.incidentLoss G i)) =
      avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) := by
  exact avg_congr fun i => avg_swap_weight F.w F.p (F.removed G i)
    (fun j x => F.L i j (F.X i x) (F.X j x))

namespace Hyp

lemma testCost_le {S : Type*} [Fintype S] [DecidableEq S]
    (h : F.Hyp) (hG : F.Min G) {Z : Ω → S} (hZ : ent F.p G Z ≤ F.D) :
    F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  refine (h.test_bound hG hZ).trans_eq ?_
  rw [testFactor, add_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_mul (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) h.hC), mul_assoc]

lemma pairCost_raw (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ 2 * F.ε + 2 * Real.sqrt (Real.sqrt F.H * F.ε) +
      2 * Real.sqrt (F.H * (2 * (F.C * F.ε))) + 6 * Real.sqrt (2 * (F.C * F.ε)) := by
  have hb := avg_mono h.hw fun j => avg_mono h.hw fun i => h.pair_bound G i j
  have h₁ := h.incident_removed hG
  rw [← incidentLoss_sum] at h₁
  have h₂ := h₁
  rw [avg_swap] at h₂
  refine hb.trans ?_
  simp only [avg_add, mul_avg, avg_const h.hw1]
  have hδ := h.delta_bound hG
  unfold delta at hδ
  linarith only [hδ, h₁, h₂, h.resCost_mean hG]

lemma pairCost_le (h : F.Hyp) (hG : F.Min G) :
    F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε := by
  have hε : F.ε ≤ Real.sqrt F.ε :=
    Real.le_sqrt_of_sq_le (by nlinarith [h.ε_nonneg, h.he])
  have hc : 0 ≤ 2 * F.C := mul_nonneg (by norm_num) h.hC
  have hv : Real.sqrt (2 * (F.C * F.ε)) = Real.sqrt (2 * F.C) * Real.sqrt F.ε :=
    by rw [← mul_assoc, Real.sqrt_mul hc]
  have hu : Real.sqrt (F.H * (2 * (F.C * F.ε))) =
      Real.sqrt (F.H * (2 * F.C)) * Real.sqrt F.ε := by
    rw [← mul_assoc 2, ← mul_assoc, Real.sqrt_mul (mul_nonneg h.H_nonneg hc)]
  refine (h.pairCost_raw hG).trans ?_
  rw [hv, hu, Real.sqrt_mul (Real.sqrt_nonneg _)]
  change _ ≤ (2 + 2 * Real.sqrt (Real.sqrt F.H) + 2 * Real.sqrt (F.H * (2 * F.C)) +
    6 * Real.sqrt (2 * F.C)) * Real.sqrt F.ε
  linarith only [hε]

/-- The same deterministic finite partition controls both replacements,
uniformly in any finite test alphabet chosen afterwards. -/
theorem exists_comparison (h : F.Hyp) :
    ∃ G : Ω → Label Ω, F.Min G ∧
      F.pairCost G ≤ pairFactor F.C * Real.sqrt F.ε ∧
      ∀ {S : Type*} [Fintype S] [DecidableEq S] (Z : Ω → S), ent F.p G Z ≤ F.D →
        F.testCost G Z ≤ testFactor F.C * Real.sqrt F.ε := by
  obtain ⟨G, hG⟩ := exists_minLabel F.p F.Y F.w (rowPenalty F.m F.A)
  exact ⟨G, hG, h.pairCost_le hG, fun _ => h.testCost_le hG⟩

end Hyp
end Model
end Chowla.Entropy.Row

