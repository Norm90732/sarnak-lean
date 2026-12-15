module

public import Chowla.Direct.Joint
public import Chowla.Direct.Readout
public import Chowla.Direct.ProductScale
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestComplement

/-! # A common degree and one model for a bundle of native tracks -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open Real (exp exp_add exp_pos)
open scoped TensorProduct Classical

namespace Chowla.Direct

open Minimax (Track track admitted)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Geometry

variable {s t d : ℕ} (D : Geometry s d) (hst : s ≤ t)

def raise : Geometry t d := { L := D.L, model := D.model.raiseStep hst }

theorem raise_bound {x : ℝ} (hD : D.model.GeometryComplexityLE x) :
    (D.raise hst).model.GeometryComplexityLE x :=
  D.model.raiseStep_geometry hst hD

/-- The higher layers are already zero. Every trajectory in the
raised group still reads as a trajectory of the original degree. -/
def raisedReadout {x : ℝ} (hx : 0 ≤ x) (hD : D.model.GeometryComplexityLE x) :
    Readout (track (D.raise hst)) (track D) ((x+2)^2) where
  view := D.model.raiseStepProjection hst
  lip a b := by
    let := (D.model.raiseStep hst).metricSpace
    let := D.model.metricSpace
    have hle := coordinateLipschitzBound_le_exp d d 1 hx hD.1 hD.1
      (by simpa using Real.one_le_exp_iff.mpr hx)
    exact ((D.model.raiseStepProjection_lipschitz hst).dist_le_mul a b).trans
      (mul_le_mul_of_nonneg_right hle ((track (D.raise hst)).nonneg a b))
  lift g := ⟨D.model.raiseStepRealOrbit hst g,
    fun n => D.model.raiseStepProjection_orbit hst g (fun _ => n)⟩
  down g := by
    change (D.raise hst).Orbit at g
    let h : D.Orbit := NilpotentLieFiltration.polynomialOrbitOfLog g.log g.adapted
    exact ⟨h,fun n => D.model.raiseStepProjection_orbit hst h (fun _ => n)⟩

end Geometry

/-- Taking the sup of the coordinate distances introduces no factor
depending on the number of coordinates, even for an empty product. -/
def jointReadout {m s : ℕ} {d : Fin m → ℕ} (D : ∀ i, Geometry s (d i))
    (A : Fin m → Track) {x : ℝ} (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x)
    (hD : ∀ i, (D i).model.GeometryComplexityLE x)
    (R : ∀ i, Readout (track (D i)) (A i) ((x+2)^2)) :
    Readout (track (Joint.space D)) (Track.bundle A) (growth x) where
  view z i := (R i).view (Joint.view D i z)
  lip a b := by
    refine Real.iSup_le ?_ (mul_nonneg (exp_pos _).le ((track (Joint.space D)).nonneg a b))
    intro i
    have hι : (Fintype.card (Fin m):ℝ) ≤ x := by simpa using hm
    refine ((R i).lip _ _).trans
      ((mul_le_mul_of_nonneg_left (Joint.lip D hx hι hD i a b) (exp_pos _).le).trans ?_)
    rw [← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (readout hx))
      ((track (Joint.space D)).nonneg _ _)
  lift a := by
    choose g hg using fun i => (R i).lift (a i)
    refine ⟨Joint.combine D g, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_combine D i g n)).trans (hg i n)
  down g := by
    choose a ha using fun i => (R i).down (Joint.project D i g)
    refine ⟨a, fun n => ?_⟩
    funext i
    exact (congrArg (R i).view (Joint.view_read D i g n)).trans (ha i n)

/-- The bundle of all witness tracks can be represented on one native
base manifold of any larger prescribed degree. -/
theorem assemble {m s t : ℕ} (hst : s ≤ t) {q x : ℝ}
    (hx : 0 ≤ x) (hm : (m:ℝ) ≤ x) (hq : q ≤ x)
    (A : Fin m → Track) (hA : ∀ i, admitted s q (A i)) :
    ∃ d, ∃ D : Geometry t d, D.model.GeometryComplexityLE (growth x) ∧
      Nonempty (Readout (track D) (Track.bundle A) (growth x)) := by
  unfold Minimax.admitted at hA
  choose d D hD hEq using hA
  let E := fun i => (D i).raise hst
  have hc (i) := (hD i).mono (D i).model hq
  have he (i) : (E i).model.GeometryComplexityLE x :=
    (D i).raise_bound hst (hc i)
  have R (i) : Nonempty (Readout (track (E i)) (A i) ((x+2)^2)) := by
    rw [hEq i]
    exact ⟨(D i).raisedReadout hst hx (hc i)⟩
  refine ⟨_,Joint.space E,?_,⟨jointReadout E A hx hm he (fun i => (R i).some)⟩⟩
  exact (Joint.bound E hx (by simpa using hm) he).mono _ (geometry hx)

end Chowla.Direct
