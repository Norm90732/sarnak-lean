import Mathlib

/-!
Two exact target types taken from Left to Solve, statement by @Dugongue
and submitted reduction by @Norm90732. See the text in originals/.
Only the binder outside each proposition is changed. These definitions
are independent of the imported proof libraries.
-/
namespace ExternalTarget
open Filter Topology ArithmeticFunction

def Sarnak : Prop :=
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (f : X → ℂ), Continuous f → ∀ x : X,
          Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
              ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
            atTop (𝓝 0)

def WeightedBlocks : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    ∃ b : ℕ → ℕ → ℝ, (∀ N n, 0 ≤ b N n) ∧
      (∀ᶠ N : ℕ in atTop, ∑ n ∈ Finset.range N, b N n ≤ ε * N * H) ∧
      ∀ w : ℕ → ℝ, (∀ i < H, |w i| ≤ 1) → ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.range N, max 0
          (|∑ i ∈ Finset.range H, (moebius (n + 1 + i) : ℝ) * w i| - ε * H - b N n))
          ≤ ε * N * H / Real.exp (d * H)

end ExternalTarget
