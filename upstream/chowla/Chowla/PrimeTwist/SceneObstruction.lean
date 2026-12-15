module

public import Chowla.PrimeTwist.LinksObstruction
public import Chowla.PrimeTwist.Frequent
public import Chowla.Lift.Normalize
public import Chowla.Bipartition.Final
public import Chowla.Terminal.ReductionStep

/-!
# The nonabelian horizontal obstruction

The bound on the degree and the rate exponent are independent of the
scene, the graph, the two-step coordinates and the nilmanifold.
-/

@[expose] public noncomputable section

set_option autoImplicit false
open Filter Topology
open scoped Classical

namespace Chowla.PrimeTwist.Spectrum
open Chowla.Terminal Chowla.Direct Chowla.MarkedGraph Chowla.Levels
open OAI.Erdos3 Real ErdosGRH
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

universe u

variable {a b B C : ℝ} {j : ℕ}

/-- A common horizontal obstruction on an arbitrary finite vertex type.
Each selected vertex admits a rational approximating polynomial. -/
theorem eventually_links_obstructed (hGRH : DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b) (s d k l : ℕ) :
    ∃ A k' : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ {G : Geometry s d} {ι : Type u} [Fintype ι]
        {E : Chowla.Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} (T : ι → Nil G),
        (∃ x y : G.L, ⁅x,y⁆ ≠ 0) → G.model.GeometryComplexityLE (log (rate D.x l)) →
        Graph E z f D.U D.X D.h D.Q (1 / rate D.x k) → Links D G z T E l →
        Obstructed D G z T A k' := by
  refine ⟨2*s,obstructionIndex (projectionCost k (l+1)),?_⟩
  exact eventually_links_obstructed_of.{u} hb s d k l (localProjection s d)
    (fun r _ => eventually_frequent.{u,0} hGRH r (2*s)
      (Chowla.Lift.Poly.normalization.{u,0} hGRH r (2*s) _))

/-- The two-step projection input to terminal dimension reduction. -/
theorem projection (hGRH : DirichletLNonvanishingRightOfHalf) (hb : 1000000 ≤ b)
    (s d : ℕ) : Chowla.Terminal.Projection (scenes a b B C j) s d :=
  fun k l _ _ => eventually_links_obstructed.{0} hGRH hb s d k l

end Chowla.PrimeTwist.Spectrum
