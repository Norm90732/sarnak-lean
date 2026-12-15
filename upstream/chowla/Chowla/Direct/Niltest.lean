module

public import Chowla.Direct.Transfer
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestDetection

/-! # Direct estimate for a nilsequence on a subinterval

This is the interval-cut direct estimate of Appendix A.8 for the
rational filtered nilmanifolds in the Progressions library. It uses the
library's cyclic niltest detector, with the cut removed by the preceding
transfer theorem. The estimate is uniform in the dimension, the
polynomial orbit, and the location of the cut.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

/-- A correlation of size at least exp(−p) with an interval-cut niltest
of degree s and log-complexity at most p gives a quantitative lower
bound for the normalized Gowers norm of order s + 1. -/
theorem exists_cut_niltest_detection.{u} (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      0 ≤ p → ∀ w : Fin 1 → ℕ, (∀ i, 0 < w i) →
      ∀ T : D.Niltest w, T.ComplexityLE p →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ v : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ≤ 1) →
      Real.exp (-p) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => T.eval (fun _ => x) * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x)‖ →
      Real.exp (-((p + C) ^ C)) ≤
        finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v := by
  obtain ⟨c, _, hdet⟩ := exists_cyclicNiltestDetection.{u} s
  obtain ⟨C, hC, htransfer⟩ := exists_cut_transfer s hs c
  refine ⟨C, hC, ?_⟩
  intro L _ _ d _ _ _ _ D p hp w hw T hT
  apply htransfer p hp (fun x => T.eval (fun _ => x))
  exact hdet D (p + 8) (by linarith) w hw T (hT.mono (by linarith))

end Chowla.Direct
