module

public import Chowla.Vertical.Top
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestVerticalBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Top-layer frequency extraction preserving every existing equivariance -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open scoped TensorProduct

/-- A biased test on any nonempty finite set of integers admits a biased
top-layer component with the same orbit. Every existing transformation
law, in particular the character on a designated central line, survives. -/
theorem top_frequency :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (D : RationalFilteredNilmanifold L s d) (T : D.Niltest (fun _ : Unit => 1))
      {p : ℝ}, 0 ≤ p → T.ComplexityLE p → ∀ S : Finset (Unit → ℤ), S.Nonempty →
      Real.exp (-p) ≤ ‖𝔼 x ∈ S, T.eval x‖ →
      ∃ (U : D.Niltest (fun _ : Unit => 1)) (η : L →ₗ[ℚ] ℚ),
        U.orbit = T.orbit ∧ U.ComplexityLE ((p+C)^C) ∧
        (∀ i, rationalLogHeight (η (D.basis i)) ≤ (p+C)^C) ∧
        (∀ z : D.RealGroup, z ∈ D.filtration.realification.subgroup s → ∀ x,
          U.observable (z • x) =
            character ((realifyFunctional η z.coord : ℝ) : CircleFourier.Circle) * U.observable x) ∧
        (∀ (z : D.RealGroup) (c : ℂ), (∀ x, T.observable (z • x) = c*T.observable x) →
          ∀ x, U.observable (z • x) = c*U.observable x) ∧
        Real.exp (-((p+C)^C)) ≤ ‖𝔼 x ∈ S, U.eval x‖ := by
  obtain ⟨C,hC,hcost⟩ := top_budget
  refine ⟨C,hC,?_⟩
  intro L _ _ s d _ _ _ _ D T p hp ht S hs hbias
  obtain ⟨J,inst,η,V,hcard,hh,hV,hη,_,hz,_,herr⟩ :=
    T.exists_controlled_vertical_decomposition (by linarith : 0 ≤ p+1)
      (ht.mono (by linarith)) (Real.exp (-p)/2) (by positivity) (half_inv_budget p)
  exact select_top D T hp (verticalDecompositionBudget_nonneg (by linarith : 0 ≤ p+1))
    (hcost p hp) S hs hbias η V hcard hh hV hη hz herr

end Chowla.Vertical

