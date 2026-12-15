module

public import Chowla.Subdirect.RealForm
public import Chowla.Subdirect.Graph
public import OAI.Combinatorics.Progressions.Estimates.PetalComparisonTree

/-! # Rational alternatives after extending scalars to the real numbers -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open OAI.Erdos3
namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {K : LieSubalgebra ℚ (L × L)}
  {χ : L →ₗ[ℚ] ℚ} {φ : L ≃ₗ⁅ℚ⁆ L}

theorem LeftCenter.real_mem (h : LeftCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion (z,(0:L)) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem RightCenter.real_mem (h : RightCenter K) (r : ℝ) {z : L}
    (hz : z ∈ LieAlgebra.center ℚ L) :
    r • rationalLieInclusion ((0:L),z) ∈ realificationLieSubalgebra K :=
  (realificationLieSubalgebra K).smul_mem r
    ((rational_inclusion_mem_realificationLieSubalgebra_iff K _).mpr (h z hz))

theorem realForm_zero_of_zero (π : L × L →ₗ⁅ℚ⁆ L) (h : ∀ x ∈ K, χ (π x) = 0)
    (x : ℝ ⊗[ℚ] (L × L)) (hx : x ∈ realificationLieSubalgebra K) :
    realForm χ (realificationLieHom π x) = 0 := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    change realForm χ (r ⊗ₜ[ℚ] π x.val) = 0
    rw [realForm_tmul, h _ x.property, Rat.cast_zero, mul_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, add_zero]

theorem Obstruction.real_zero (h : Obstruction K χ) :
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.fst ℚ L L) x) = 0) ∨
    (∀ x ∈ realificationLieSubalgebra K,
      realForm χ (realificationLieHom (LieHom.snd ℚ L L) x) = 0) := by
  rcases h.2.2 with hl | hr
  · exact Or.inl (realForm_zero_of_zero _ (fun x hx => hl _ _ hx))
  · exact Or.inr (realForm_zero_of_zero _ (fun x hx => hr _ _ hx))

theorem Graph.real_eq (h : Graph K φ) {x : ℝ ⊗[ℚ] (L × L)}
    (hx : x ∈ realificationLieSubalgebra K) :
    realificationLieHom (LieHom.fst ℚ L L) x =
      realificationLieHom φ.toLieHom (realificationLieHom (LieHom.snd ℚ L L) x) := by
  obtain ⟨u,rfl⟩ := hx
  induction u using TensorProduct.inductionOn with
  | tmul r x =>
    exact congrArg (fun z => r ⊗ₜ[ℚ] z) ((h x.val.1 x.val.2).mp x.property)
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {s t : ℕ} {hnil : layer L s = ⊥} {hnil₂ : layer (L × L) t = ⊥}

open NilpotentLieBCHGroup

theorem Graph.group_eq (h : Graph K φ)
    {x : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂)}
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L) x =
      realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
        (realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L) x) :=
  NilpotentLieBCHGroup.ext (h.real_eq (x := x.coord) hx)

/-- After comparison on the subgroup, all dependence on the original
    factors can be absorbed into a single left and right error. -/
theorem graph_factorization {G : Type*} [Group G] (ψ : G →* G) (u v : G) (h : G)
    (u' v' : G) :
    u * ψ h * v = (u * ψ u'⁻¹) * ψ (u' * h * v') * (ψ v'⁻¹ * v) := by
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left]

theorem Graph.factor (h : Graph K φ)
    (u x v : NilpotentLieBCHGroup (ℝ ⊗[ℚ] (L × L)) t (realification_lowerCentralSeries_eq_bot hnil₂))
    (hx : x ∈ realificationSubgroup (hnil := hnil₂) K) :
    let l := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.fst ℚ L L)
    let r := realificationMap (hnil := hnil₂) (hM := hnil) (LieHom.snd ℚ L L)
    let ψ := realificationMap (hnil := hnil) (hM := hnil) φ.toLieHom
    l (u*x*v) = (l u * ψ (r u)⁻¹) * ψ (r (u*x*v)) * (ψ (r v)⁻¹ * l v) := by
  intro l r ψ
  have he : l x = ψ (r x) := h.group_eq hx
  rw [map_mul l, map_mul l, he, map_mul r, map_mul r]
  exact graph_factorization ψ _ _ _ _ _

end Chowla.Subdirect
