module

public import Chowla.Terminal.Locations
public import Chowla.Terminal.Rate

/-! # Archimedean twists on a separated family of terminal intervals -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Terminal.Scene
open MarkedGraph Levels.Band

/-- The frequency is shared by all intervals. The subinterval, period
and multiplier are allowed to depend on the interval. -/
def Archimedean (D : Scene) (k : ℕ) : Prop :=
  ∀ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) →
    ∀ t : ℝ, |t| ≤ (D.X:ℝ)^k →
    ∀ (l r q : ℕ → ℕ) (ψ : ℕ → ℕ → ℂ),
    (∀ u ∈ V, u ≤ l u ∧ r u ≤ u+D.h) →
    (∀ u ∈ V, 0 < q u ∧ (q u:ℝ) ≤ rate D.x k) →
    (∀ u ∈ V, Function.Periodic (ψ u) (q u)) →
    (∀ u ∈ V, ∀ n, ‖ψ u n‖ ≤ 1) →
    ∑ u ∈ V, ‖∑ n ∈ Ico (l u) (r u),
      (F D.S (mark D.U) D.j n : ℂ) * ψ u n * (n:ℂ)^((t:ℂ)*Complex.I)‖ ≤
      (D.X:ℝ) / rate D.x k

end Chowla.Terminal.Scene
