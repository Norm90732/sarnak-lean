module

public import Chowla.Direct.Target
public import Chowla.Direct.Tuple
public import OAI.Combinatorics.Progressions.Nilpotent.CyclicNiltestApproximation

/-! # Product manifold for a finite tuple of tracks

The product lifts tuples of polynomial trajectories simultaneously.
Each coordinate projection is a filtered Lie map and its value agrees
before as well as after passage to the lattice quotient.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Real (exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (track)
open NilpotentLieFiltration (piRealOrbit_eval)

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Joint

variable {ι : Type} [Fintype ι] {s : ℕ} {d : ι → ℕ} (D : ∀ i, Geometry s (d i))

theorem bound {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) :
    (space D).model.GeometryComplexityLE ((p+2)^2) :=
  pi_geometry (factors D) hp hι hD

def view (i : ι) : (space D).model.Space → (D i).model.Space :=
  productProjection (factors D) i

theorem height (i : ι) {p : ℝ} (hp : 0 ≤ p) (k : Fin (d i))
    (j : Fin (Fintype.card (Σ i, Fin (d i)))) :
    rationalLogHeight ((D i).model.basis.repr (projection D i ((space D).model.basis j)) k) ≤ p :=
  rationalLogHeight_le_of_height (productProjection_matrix_height (factors D) i j k)
    (by simpa using Real.one_le_exp_iff.mpr hp)

theorem view_read (i : ι) (g : (space D).Orbit) (n : ℕ) :
    view D i ((track (space D)).read g n) = (track (D i)).read (project D i g) n :=
  congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
    (projectOrbit_eval (space D).model.filtration (D i).model.filtration
      (projection D i) (layers D i) g (fun _ => n)).symm

theorem view_combine (i : ι) (g : ∀ i, (D i).Orbit) (n : ℕ) :
    view D i ((track (space D)).read (combine D g) n) = (track (D i)).read (g i) n := by
  rw [view_read,project_combine]

theorem lip {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (hD : ∀ i, (D i).model.GeometryComplexityLE p) (i : ι)
    (x y : (space D).model.Space) :
    (track (D i)).d (view D i x) (view D i y) ≤
      exp ((p^2+p+3)^2) * (track (space D)).d x y := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let := (pi (factors D)).metricSpace
  let := (D i).model.metricSpace
  exact ((productProjection_lipschitz (factors D) i).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (productProjection_lipschitz_bound (factors D) hp hι hD i)
      ((track (space D)).nonneg x y))


/-- Product observable evaluated along the simultaneous trajectory. -/
def test {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) : (space D).Observable (productNiltestBudget p) := by
  let : TopologicalSpace (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topology
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).topologicalAdd
  let : ContinuousSMul ℝ (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).continuousSMul
  let : T2Space (ℝ ⊗[ℚ] (∀ i, (D i).L)) := (space D).hausdorff
  let T := fun i => (a i).val
  have hc (i : ι) : (T i).ComplexityLE p := (a i).property.1
  have hb (i : ι) : (T i).normBound ≤ 1 := (a i).property.2
  exact ⟨unitBoundedPiNiltest (factors D) T hp hι hc hb,
    unitBoundedPiNiltest_complexity (factors D) T hp hι hc hb,le_rfl⟩

theorem test_orbit {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) :
    (test D hp hι a).val.orbit = combine D (fun i => (a i).val.orbit) := rfl

theorem test_observable {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (z : (space D).model.Space) :
    (test D hp hι a).val.observable z = ∏ i, (a i).val.observable (view D i z) := rfl

theorem test_eval {p : ℝ} (hp : 0 ≤ p) (hι : (Fintype.card ι:ℝ) ≤ p)
    (a : ∀ i, (D i).Observable p) (x : Unit → ℤ) :
    (test D hp hι a).val.eval x = ∏ i, (a i).val.eval x := by
  rw [Niltest.eval,test_observable,test_orbit]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (a i).val.observable
    (congrArg (QuotientGroup.mk : (D i).model.RealGroup → (D i).model.Space)
      (piRealOrbit_eval (fun j => (D j).model.filtration) (fun j => (a j).val.orbit) x i))

end Joint
end Chowla.Direct
