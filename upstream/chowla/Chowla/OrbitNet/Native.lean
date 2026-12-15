module

public import Chowla.OrbitNet.Metric
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestBasepointNormalization

/-! # Entropy of the univariate orbits on a fixed rational nilmanifold -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- One Lipschitz observable on the fixed space gives a family over all
polynomial orbits, with a logarithmic bound on the number of bits needed
to specify any initial segment up to uniform error η. -/
theorem orbit_labels (D : RationalFilteredNilmanifold L s d)
    (F : D.Space → ℂ) {K : ℝ≥0} (hF : letI := D.metricSpace; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit D.filtration.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point D.filtration.realification D.realLattice x t) -
              F (point D.filtration.realification D.realLattice y t)‖ ≤ η :=
  metric_labels D.filtration D.basis D.lattice D.grid_pos D.inner_grid D.outer_grid F hF

end Chowla.OrbitNet
