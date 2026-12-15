module

public import Chowla.OrbitNet.Reduced
public import OAI.Combinatorics.Progressions.Nilpotent.BCHSmoothPartitionBudget

/-! # Passing from the quotient metric to the polynomial coordinates -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s l : ℕ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  (G : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem translated_bound (Γ : Subgroup G.realification.Group)
    (hΓ : IsClosed (Γ : Set G.realification.Group)) (F : G.realification.Group ⧸ Γ → ℂ)
    {K : ℝ≥0} (hF : letI := quotientMetricSpace (e.baseChange ℝ) Γ hΓ; LipschitzWith K F)
    (a b : G.realification.Group) :
    ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ (K:ℝ)*relativeSize G e a b := by
  let := rightMetricSpace (hnil := G.realification.lowerCentralSeries_eq_bot) (e.baseChange ℝ)
  let := quotientMetricSpace (e.baseChange ℝ) Γ hΓ
  have hmk := quotientMetricSpace_lipschitz_mk (e.baseChange ℝ) Γ hΓ
  have hl : LipschitzWith K (fun x : G.realification.Group => F (QuotientGroup.mk x)) := by
    simpa only [mul_one, Function.comp_def] using hF.comp hmk
  rw [← dist_eq_norm]
  exact (hl.dist_le_mul a b).trans (mul_le_mul_of_nonneg_left
    (dist_le_coordinateL2Norm_mul_inv (e.baseChange ℝ) a b) K.coe_nonneg)

variable (Λ : Subgroup G.Group)
local notation "Γ" => Λ.map NilpotentLieBCHGroup.realificationHom

theorem metric_labels (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Λ)
    (hout : bchSubgroupCoordinates e Λ ⊆ denominatorGrid l)
    (F : G.realification.Group ⧸ Γ → ℂ) {K : ℝ≥0}
    (hF : letI := realificationQuotientMetricSpace e Λ l hl hout; LipschitzWith K F) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η :=
  grid_labels G e Λ hl hin F K.coe_nonneg
    (translated_bound G e Γ (realification_subgroup_closed_discrete e Λ l hl hout).1 F hF)

end Chowla.OrbitNet
