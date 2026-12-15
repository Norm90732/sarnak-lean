/-
SPDX-License-Identifier: Apache-2.0

Adapted from Chowla/Terminal/Proof.lean and Chowla.lean in
https://github.com/Vlado-V/ordinary-chowla at eb022d3b81880c295389e55757edebb56e03eb8d
(Vlado Vojdanovski and OpenAI Codex agents). The modification supplies the
half-plane nonvanishing theorem directly at the four places that use it.

The imported theorem is from grh-compact/src/Main.lean in
https://github.com/lsernau/grh-lean at 72fead102f663d5c7a407964a13dc0cf9d977207
(Levent Alpöge with Claude). The bridge definition in ErdosGRH is adapted
by the Chowla project from Rahil Banthia's work.
-/
import Main
import Chowla

set_option autoImplicit false

namespace SarnakClosure

/-- The final dimension induction uses nonvanishing for all characters. -/
private theorem terminal_estimate (h : ErdosGRH.DirichletLNonvanishingRightOfHalf) :
    Chowla.Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : Chowla.Terminal.AllDescent 1000000 := by
    refine Chowla.Terminal.all_descent h hb ?_
    intro a B C j _ _ _
    exact {
      detector := Chowla.Terminal.native_detector
      vertical := Chowla.Vertical.reduction
      pair := fun s => by
        obtain ⟨c, hc, hcriterion⟩ := Chowla.StepDrop.criterion.{0} s
        exact Chowla.Pair.comparison hc hcriterion
      scalar := fun d => Chowla.Lift.Poly.lipschitz.{0} h (d + 1) 1
      alignment := Chowla.Forbidden.aligned
      projection := fun s d _ => Chowla.PrimeTwist.Spectrum.projection h hb s d
      elimination := fun s d _ => Chowla.Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => Chowla.Terminal.AllDescent.marked hb hd hn

/-- Ordinary Liouville correlations for each nonempty finite set of shifts.
The two half-plane predicates agree by unfolding their definitions. -/
theorem ordinary : Chowla.ShiftChowla := by
  have h : ErdosGRH.DirichletLNonvanishingRightOfHalf :=
    _root_.LFunction_ne_zero_of_half_lt_re
  exact Chowla.Minimax.ordinary_of_native (Chowla.Ladder.theta_of_grh h)
    (terminal_estimate h) Chowla.Minimax.all_comparisons
    Chowla.Direct.exists_source Chowla.Direct.exists_native_inverse

end SarnakClosure
