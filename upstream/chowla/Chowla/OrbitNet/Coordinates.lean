module

public import Chowla.OrbitNet.Orbit
public import OAI.Combinatorics.Progressions.Estimates.RealifiedMultidegree
public import OAI.Combinatorics.Progressions.Geometry.CoordinateSupNorm
public import OAI.Combinatorics.Progressions.Nilpotent.BCHNonlinearRemainder

/-! # Polynomial sensitivity on a rational BCH quotient

Right translation reduces the distance estimate to the group identity.
The degree of the bound in the size of the coordinate box is fixed, so
it contributes linearly to the logarithm of the number of labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct Classical

namespace Chowla.OrbitNet

variable {L ι : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

private lemma finite_height (c : ι → ι → ι → ℚ) :
    ∃ H : ℕ, ∀ i j k, RationalHeightLE (c i j k) H := by
  let h (a : ι × ι × ι) := max (c a.1 a.2.1 a.2.2).num.natAbs (c a.1 a.2.1 a.2.2).den
  refine ⟨univ.sup h,?_⟩
  intro i j k
  exact max_le_iff.mp (le_sup (f := h) (mem_univ (i,j,k)))

variable (G : NilpotentLieFiltration L s) (Γ : Subgroup G.realification.Group)
  (e : Module.Basis ι ℚ L)

def relativeSize (a b : G.realification.Group) : ℝ :=
  coordinateL2Norm ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)

private theorem size_control :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : G.realification.Group, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |(e.baseChange ℝ).repr a.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr b.coord i| ≤ B) →
      (∀ i, |(e.baseChange ℝ).repr a.coord i - (e.baseChange ℝ).repr b.coord i| ≤ ε) →
      relativeSize G e a b ≤ C * B^(s*(2*Fintype.card ι+1)) * ε := by
  obtain ⟨H,hH⟩ := finite_height (lieStructureConstants e)
  let d := Fintype.card ι
  refine ⟨(d + 1:ℝ) * bchBoxCoordinateBound s d H 1,
    mul_nonneg (by positivity) (bchBoxCoordinateBound_nonneg _ _ _ zero_le_one),?_⟩
  intro a b B ε hB hε ha hb hab
  have hcoord := lieBCH_sub_coordinates_bound (e.baseChange ℝ) (lieStructureConstants e)
    (fun i j k => (realLieBasis_structure e i j k).symm) hH
    G.realification.lowerCentralSeries_eq_bot a.coord b.coord hB hε.le ha hb hab
  refine (coordinateL2Norm_le_card_bound ((e.baseChange ℝ).equivFun (a * b⁻¹).coord)
    (mul_nonneg (bchBoxCoordinateBound_nonneg s d H (zero_le_one.trans hB)) hε.le)
    hcoord).trans_eq ?_
  simp only [bchBoxCoordinateBound, one_pow, mul_one, mul_assoc, d]

/-- The only metric input is the bound at the identity for the
right-translated difference of two points. -/
theorem coordinate_labels (F : G.realification.Group ⧸ Γ → ℂ)
    (hr : Reduction G.realification Γ (e.baseChange ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hF : ∀ a b : G.realification.Group,
      ‖F (QuotientGroup.mk a) - F (QuotientGroup.mk b)‖ ≤ K * relativeSize G e a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : Orbit G.realification → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h →
            ‖F (point G.realification Γ x t) - F (point G.realification Γ y t)‖ ≤ η := by
  obtain ⟨C,hC,hbound⟩ := size_control G e
  refine chart_labels G.realification Γ (e.baseChange ℝ) F hr
    (mul_nonneg hK hC) (s*(2*Fintype.card ι+1)) ?_
  intro x y B ε hB hε hx hy hxy
  refine (hF ⟨x⟩ ⟨y⟩).trans ?_
  rw [mul_assoc K C, mul_assoc K]
  exact mul_le_mul_of_nonneg_left (hbound _ _ _ _ hB hε hx hy hxy) hK

end Chowla.OrbitNet
