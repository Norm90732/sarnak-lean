module

public import Chowla.OrbitNet.Coordinates
public import Chowla.OrbitReduction.Net

/-! # Entropy for a fixed rational polynomial-orbit family

A single inner lattice grid is enough to bound the coefficients.
The dimensions, basis, and observable remain fixed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L) (Λ : Subgroup G.Group)

local notation "Γ" => Λ.map NilpotentLieBCHGroup.realificationHom

/-- A logarithmic bound in the word length and reciprocal accuracy, for
the right-translation estimate on a fixed quotient. -/
theorem grid_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (F : G.realification.Group ⧸ Γ → ℂ) {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η :=
  coordinate_labels G Γ e F (OrbitReduction.reduction G e Λ hl hin) hK hF

end Chowla.OrbitNet
