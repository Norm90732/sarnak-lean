module

public import Chowla.GRH.Bridge
public import Chowla.Terminal.Induction
public import Chowla.Minimax.Endpoint
public import Chowla.Forbidden.Aligned
public import Chowla.Lift.Lipschitz
public import Chowla.Vertical.Reduction
public import Chowla.Horizontal.Elimination
public import Chowla.MarkedGraph.Native
public import Chowla.Pair.Comparison
public import Chowla.StepDrop.Native
public import Chowla.PrimeTwist.SceneObstruction

/-! # The marked estimate for every native source -/

public section
set_option autoImplicit false

namespace Chowla.Terminal
open MarkedGraph

/-- The terminal dimension induction applies simultaneously to every geometry
in the finite family defining a native source. -/
theorem terminal_estimate (hGRH : DirichletGRH) : Minimax.TerminalBound := by
  have hb : (1000000 : ℝ) ≤ 1000000 := le_rfl
  have hd : AllDescent 1000000 := by
    refine all_descent hGRH.nonvanishing hb ?_
    intro a B C j _ _ _
    exact {
      detector := native_detector
      vertical := Vertical.reduction
      pair := fun s => by
        obtain ⟨c,hc,h⟩ := StepDrop.criterion.{0} s
        exact Pair.comparison hc h
      scalar := fun d => Lift.Poly.lipschitz.{0} hGRH.nonvanishing (d+1) 1
      alignment := Forbidden.aligned
      projection := fun s d _ => PrimeTwist.Spectrum.projection hGRH.nonvanishing hb s d
      elimination := fun s d _ => Horizontal.elimination a 1000000 B C j s d
    }
  exact fun _ _ _ _ _ hn => hd.marked hb hn

end Chowla.Terminal
