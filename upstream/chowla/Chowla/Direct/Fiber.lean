module

public import Chowla.Direct.Joint
public import Chowla.Direct.Readout
public import Chowla.Direct.ProductScale
public import Chowla.LocalLift.Native

/-! # The projection with a fixed-dimensional fiber

The two factors are a single base model for all the sparse witnesses
and the original source model. The kernel dimension is controlled by
the latter alone. Boolean product indexing keeps both coordinate
projections on the original rational bases.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 Module
open Real (exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct.Fiber

open Minimax (track)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d e : ℕ} (D : Geometry s d) (E : Geometry s e)

def dim (d e : ℕ) : Bool → ℕ
  | false => d
  | true => e

def pair : ∀ i, Geometry s (dim d e i)
  | false => D
  | true => E

abbrev space := Joint.space (pair D E)

abbrev projection : (space D E).L →ₗ⁅ℚ⁆ D.L :=
  Joint.projection (pair D E) false

/-- An element in the kernel is determined entirely by its fiber
coordinate. -/
theorem kernel :
    finrank ℚ (LinearMap.ker (projection D E).toLinearMap) ≤ e := by
  let K := LinearMap.ker (projection D E).toLinearMap
  let j : K →ₗ[ℚ] E.L :=
    (Joint.projection (pair D E) true).toLinearMap.comp K.subtype
  have hj : Function.Injective j := by
    intro x y h
    apply Subtype.ext
    funext b
    cases b with
    | false =>
      exact (LinearMap.mem_ker.mp x.property).trans (LinearMap.mem_ker.mp y.property).symm
    | true => exact h
  let : FiniteDimensional ℚ E.L := E.model.basis.finiteDimensional_of_finite
  simpa only [finrank_eq_card_basis E.model.basis,Fintype.card_fin] using
    LinearMap.finrank_le_finrank_of_injective hj

theorem pair_bound {r : ℝ} (hD : D.model.GeometryComplexityLE r)
    (hE : E.model.GeometryComplexityLE r) (i : Bool) :
    (pair D E i).model.GeometryComplexityLE r := by
  cases i
  · exact hD
  · exact hE

theorem data {r p : ℝ} {k : ℕ} (hr : 2 ≤ r) (hp : growth r ≤ p) (hk : e ≤ k)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    LocalLift.Data (space D E).model D.model (projection D E) k p := by
  have hr0 : 0 ≤ r := by linarith
  have hrp := (le_growth r).trans hp
  refine ⟨?_,hD.mono D.model hrp,?_,Joint.layers (pair D E) false,(kernel D E).trans hk⟩
  · exact (Joint.bound (pair D E) hr0 (by simpa using hr) (pair_bound D E hD hE)).mono _
      ((geometry hr0).trans hp)
  · exact Joint.height (pair D E) false (hr0.trans hrp)

def combine (g : D.Orbit) (h : E.Orbit) : ∀ i, (pair D E i).Orbit
  | false => g
  | true => h

/-- Every prescribed pair lifts, and every possible global lift reads
as the same base trajectory with an arbitrary fiber trajectory. -/
def productReadout {r : ℝ} (hr : 2 ≤ r)
    (hD : D.model.GeometryComplexityLE r) (hE : E.model.GeometryComplexityLE r) :
    ProductReadout (track (space D E)) (track D) (track E)
      (Joint.project (pair D E) false) (growth r) where
  view x := (Joint.view (pair D E) false x,Joint.view (pair D E) true x)
  lip x y := by
    have hr0 : 0 ≤ r := by linarith
    have hι : (Fintype.card Bool:ℝ) ≤ r := by simpa using hr
    have h (i : Bool) := (Joint.lip (pair D E) hr0 hι (pair_bound D E hD hE) i x y).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (ProductScale.projection hr0))
        ((track (space D E)).nonneg x y))
    exact max_le (h false) (h true)
  lift g h := by
    let u := combine D E g h
    exact ⟨Joint.combine (pair D E) u,Joint.project_combine _ false u,fun n =>
      Prod.ext (Joint.view_combine _ false u n) (Joint.view_combine _ true u n)⟩
  down j := ⟨Joint.project (pair D E) true j,fun n =>
    Prod.ext (Joint.view_read _ false j n) (Joint.view_read _ true j n)⟩

end Chowla.Direct.Fiber
