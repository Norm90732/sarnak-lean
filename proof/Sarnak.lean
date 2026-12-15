import ExactTargets
import SarnakBlocks
import FromAffine
import FromHalfPlane

/-!
# Sarnak's Möbius disjointness conjecture

Integration by Norm90732 with Codex, Apache-2.0. For the proof libraries
and adaptations, see ATTRIBUTION.md. No target declarations are assumed.
-/

namespace SarnakClosure
open Filter Topology ArithmeticFunction

theorem mobius_even : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ i ∈ s, (moebius (n + i + 1) : ℝ)) / (N : ℝ))
      atTop (𝓝 0) :=
  even_correlations ordinary

theorem weighted_concentration : ExternalTarget.WeightedBlocks :=
  SarnakBlocks.concentration_of_even mobius_even

theorem sarnak :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (f : X → ℂ), Continuous f → ∀ x : X,
          Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
              ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
            atTop (𝓝 0) :=
  @SarnakBlocks.sarnak_of_even_correlations mobius_even

end SarnakClosure
