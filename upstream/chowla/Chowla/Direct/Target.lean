module

public import Chowla.Minimax.Native
public import Chowla.Law.Band

/-! # Required comparison for the bundle of sparse witnesses -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track admitted track)

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- At the indicated input precision, the base can contain exponentially
many factors. The extra fiber has bounded dimension independently of
that precision. -/
def BundleComparison (s s₀ k C : ℕ) (q₀ : ℝ) : Prop :=
  ∃ d : ℕ, 2 ≤ d ∧ ∀ {q : ℝ} {m : ℕ},
    2 ≤ q → (m:ℝ) ≤ 5 * exp (2*q) →
    let p := exp ((q+d)^d)
    ∀ (P H₀ H : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H → 1 ≤ T → T ≤ exp p →
      log P ≤ (H₀:ℝ)^(1/5:ℝ) → (H₀:ℝ)^(1/20:ℝ) ≤ log P →
      exp ((p+C)^C) ≤ H₀ →
      ∀ R : Fin m → Track, (∀ i, admitted s q (R i)) →
      ∀ {k' : ℕ}, k' ≤ k → ∀ F : Geometry s₀ k', F.model.GeometryComplexityLE q₀ →
        (Track.bundle R).Comparison (track F) (Law.primes P) (P*H)
          (exp q) (exp q₀) (1/T) (1/T)

end Chowla.Direct
