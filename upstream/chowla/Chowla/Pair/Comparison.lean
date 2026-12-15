module

public import Chowla.Pair.Reduction
public import Chowla.Direct.Cross
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The conjugated product construction has all the quantitative and
equivariance properties required by the comparison. -/
theorem products (s : ℕ) : ∃ a : ℕ, 2 ≤ a ∧ Products s a := by
  obtain ⟨a,ha,hcost⟩ := exists_productNiltestBudget_bound
  refine ⟨a,ha,?_⟩
  intro d G r A D hr hA hD hA' hD'
  obtain ⟨T,hT,_,horb,hev,hobs⟩ := Joint.exists_cross G hr A D hA hD hA' hD'
  refine ⟨T,Joint.view (fun _ : Bool => G),hT.mono (hcost r (by linarith)),?_,hobs,hev,?_⟩
  · exact productProjection_smul (fun _ : Bool => G.model)
  · intro i
    rw [horb]
    exact NilpotentLieFiltration.piRealOrbit_project_log (fun _ : Bool => G.model.filtration)
      (fun j => if j then D.orbit else A.orbit) i

/-- Full smallness, avoidance and splitting before using verticality. -/
theorem factorization {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Factorization s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact factor_of_products ha hprod hc h

/-- Nonabelian comparison on one edge with prescribed subgroup criterion. -/
theorem comparison {s c : ℕ} (hc : 2 ≤ c) (h : Criterion.{0} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Comparison s C := by
  obtain ⟨a,ha,hprod⟩ := products s
  exact of_products ha hprod hc h

end Chowla.Pair
