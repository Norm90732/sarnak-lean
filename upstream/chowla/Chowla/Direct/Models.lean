module

public import Chowla.Direct.Classes
public import Chowla.Direct.Grid
public import OAI.Combinatorics.Progressions.Nilpotent.CommonVariableDimensionNiltests

/-! # Representing every test on one common finite list of models

Every original word is realized exactly. The only approximation in the
eventual inverse statement comes later, from freezing the observables.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The integral grid lets equality of the finite codes induce an
isomorphism, preserving the observable values exactly. -/
theorem Grid.Same.transport {s d : ℕ} {q r : ℝ} {D E : Grid s d q} (h : Grid.Same D E)
    (hq : 0 ≤ q) (hr : q + (q + 2)^2 ≤ r) (a : D.base.Observable q) :
    ∃ b : E.base.Observable r, ∀ n : ℤ, b.val.eval (fun _ => n) = a.val.eval (fun _ => n) := by
  have hD : bchSubgroupCoordinates D.base.model.basis D.base.model.lattice =
      scaledIntegerGrid E.base.model.grid := by rw [D.lattice,h.1]
  let e := RationalFilteredNilmanifold.nativeModelEquivOfCoordinates D.base.model
    E.base.model h.2 E.base.model.grid hD E.lattice
  exact ⟨⟨e.transport a.val,
    (e.transport_complexity a.val hq a.property.1 E.budget).mono hr, a.property.2⟩,
    fun n => e.transport_eval a.val (fun _ => n)⟩

/-- The same finite family works for all lengths, input words and
shifts. The complexity exponent depends only on the filtration degree. -/
theorem exists_roster (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u := by
  obtain ⟨c,_,hgrid⟩ := exists_grid s
  let X : Polynomial ℕ := Polynomial.X
  let Q := X + (X + Polynomial.C c)^c
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget (Q + (Q + 2)^2)
  refine ⟨C,hC,?_⟩
  intro p hp
  let q := p + (p + c)^c
  have hq : 0 ≤ q := by unfold q; positivity
  have hr : q + (q + 2)^2 ≤ (p + C)^C := by
    simpa [q,Q,X,Polynomial.eval₂_pow] using hbudget p hp
  have hqr : q ≤ (p + C)^C := (le_add_of_nonneg_right (sq_nonneg _)).trans hr
  obtain ⟨B,hB⟩ := exists_grid_roster s hq hqr
  refine ⟨B,fun u hu => ?_⟩
  obtain ⟨d,D,a,rfl⟩ := hgrid p hp u hu
  obtain ⟨E,he,hE⟩ := hB d D
  obtain ⟨b,hb⟩ := he.transport hq hr a
  rw [← show (fun n : ℤ => b.val.eval (fun _ => n)) =
    (fun n : ℤ => a.val.eval (fun _ => n)) from funext hb]
  exact hE b

end Chowla.Direct
