module

public import Chowla.Direct.Frozen

/-! # Assembling a single fixed source from the native inputs

The direct estimate and the inverse need only agree on the degree.
Their complexity exponents, as well as the cost of passing to a finite
list of models, can be chosen independently.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The cyclic detector uses a single input indexed by Fin 1. The
inverse uses Unit. The relabeling incurs no loss. -/
theorem NativeWord.fin {s : ℕ} {p : ℝ} {u : ℤ → ℂ} (hu : NativeWord s p u) :
    ∃ d, ∃ D : Geometry s d, ∃ T : D.model.Niltest (fun _ : Fin 1 => 1),
      T.ComplexityLE p ∧ (fun n : ℤ => T.eval (fun _ => n)) = u := by
  obtain ⟨d,D,T,hT,_,rfl⟩ := hu
  let f := fun _ : Unit => (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ)
  have hf (i) : f i ∈ weightedSupportLE (fun _ : Fin 1 => 1) 1 :=
    weightedSupportLE_X (fun _ : Fin 1 => 1) 0
  let F := D.model.filtration.realification
  let S : D.model.Niltest (fun _ : Fin 1 => 1) :=
    {T with orbit := F.polynomialOrbitSubstitute f hf T.orbit}
  refine ⟨d,D,S,hT,funext fun n => ?_⟩
  exact congrArg (fun z : F.Group => T.observable (QuotientGroup.mk z))
    (F.polynomialOrbitSubstitute_eval f hf T.orbit (fun _ => n) (fun _ => n)
      (fun _ => MvPolynomial.aeval_X _ _))

theorem source_of_native (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ)
    (hinverse : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)))
    (hfinite : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ B : Roster s ((p + C)^C),
      ∀ u, NativeWord s p u → B.Realizes u)
    (hdirect : ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u →
      CyclicWitness s c p u) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A := by
  obtain ⟨C,_,hinv⟩ := hinverse
  obtain ⟨D,_,hroster⟩ := hfinite
  obtain ⟨c,_,hcycle⟩ := hdirect
  let p := max 2 (-log δ)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 ≤ p := by linarith
  have hδ' : exp (-p) ≤ δ := by
    rw [← exp_log hδ,exp_le_exp]
    linarith [show -log δ ≤ p from le_max_right _ _]
  let r := (p + C)^C
  have hr : 0 ≤ r := by unfold r; positivity
  have hi (M : ℕ) (hM : 0 < M) :
      Sieve.InverseOn (s+1) M δ (exp (-r)) (NativeWord s r) :=
    fun f hf hG => hinv p hp M hM f hf (hδ'.trans_lt hG)
  obtain ⟨B,hB⟩ := hroster r hr
  obtain ⟨A,hA,hI⟩ := B.exists_frozen_inverse hr hB δ hi
  have hq : 0 ≤ (r + D)^D := by positivity
  exact ⟨A,exp (-r) / 2,by positivity,hI,hA.bounds_of_cycle hs hq hcycle,_,hq,hA⟩

end Chowla.Direct
