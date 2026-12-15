module

public import Chowla.Bipartition.Raw
public import Chowla.MarkedGraph.Basic

/-! # Converting the physical edge center to the graph normalization -/

@[expose] public section
noncomputable section

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

def dilationCost (d : ℕ) := windowCost d * (((d:ℝ)+1)*100)^d

theorem graph_window (h u q : ℕ) (hh : 0 < h) :
    (100*(h:ℝ))*position h u/q = (u:ℝ)/q := by
  have hp : 0 < 100*(h:ℝ) := by positivity
  rw [position,mul_div_cancel₀ _ hp.ne']

variable {ι : Type*} [Fintype ι] {B : Bracket ι}
    {d b h u p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' Q : ℝ}

def widen (e : RawEdge B d b vx vy zx zy p q c D K ((u:ℝ)/q) (MarkedGraph.width h Q))
    (hh : 0 < h) (hq : 0 < Q) (hK : 0 ≤ K) (hu : dilationCost d * K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K'
      ((100*(h:ℝ))*position h u/q) ((100*(h:ℝ))/Q) := by
  have hr : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  have he (t : ℝ) (ht : |t - (100*(h:ℝ))*position h u/q| ≤ (100*(h:ℝ))/Q) :
      |t - (u:ℝ)/q| ≤ 100 * MarkedGraph.width h Q := by
    rw [graph_window h u q hh] at ht
    rwa [MarkedGraph.width,← mul_div_assoc]
  have hcost : windowCost d * K * (((d:ℝ)+1)*100)^d ≤ K' := by
    rw [mul_right_comm]
    exact hu
  refine ⟨e.e,e.g,e.edeg,e.gdeg,?_,?_,e.horizontal,e.central⟩
  · intro t ht i
    exact (window_extension (e.edeg i) hK hr (fun s hs => e.esmall s hs i)
      (he t ht) (by norm_num)).trans hcost
  · intro t ht
    exact (window_extension e.gdeg hK hr e.gsmall
      (he t ht) (by norm_num)).trans hcost

end Chowla.Bipartition
