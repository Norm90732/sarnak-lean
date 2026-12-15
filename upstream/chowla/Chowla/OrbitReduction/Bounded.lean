module

public import Chowla.OrbitReduction.Integral
public import Chowla.OrbitReduction.Reduce

/-! # Uniform reduction for polynomial orbits in a rational filtered group

The bound depends only on the original rational model and its inner grid.
It is independent of the number of parameters and their weights.
-/

@[expose] public section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

theorem basis_transfer {ι κ M : Type*} [Fintype ι] [Fintype κ] [AddCommGroup M]
    [Module ℝ M] (b : Basis κ ℝ M) (e : Basis ι ℝ M) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M, (∀ j, |b.repr v j| ≤ B) → ∀ i, |e.repr v i| ≤ C := by
  classical
  let f : ι → ℝ := fun i => ∑ j, B * |e.repr (b j) i|
  have hp (i : ι) : 0 ≤ f i :=
    sum_nonneg (fun j _ => mul_nonneg hB.le (abs_nonneg _))
  have hsum := sum_nonneg (s := univ) (fun i _ => hp i)
  refine ⟨1 + ∑ i, f i, by linarith, ?_⟩
  intro v h i
  have hu : f i ≤ ∑ k, f k := single_le_sum (fun k _ => hp k) (mem_univ i)
  refine le_trans ?_ (show f i ≤ 1 + ∑ k, f k by linarith)
  change |e.coord i v| ≤ f i
  conv_lhs => rw [← b.sum_repr v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _)

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

/-- Right multiplication by integer-valued polynomial corrections produces
a representative with every logarithmic coefficient in a fixed box. -/
theorem exists_bounded_representative (hl : 0 < l)
    (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {σ : Type*} (w : σ → ℕ) (p : F.realification.PolynomialOrbit w),
      ∃ q : F.realification.PolynomialOrbit w,
        Same (Γ.map NilpotentLieBCHGroup.realificationHom) q p ∧
          ∀ α i, |(e.baseChange ℝ).repr (coefficients q.log α) i| ≤ C := by
  obtain ⟨b,ω,B,h⟩ := exists_grid F e Γ hl hin
  obtain ⟨C,hC,hv⟩ := basis_transfer (b.baseChange ℝ) (e.baseChange ℝ) h.pos
  refine ⟨C,hC,?_⟩
  intro σ w p
  obtain ⟨q,hq,hq'⟩ := h.reduce p
  exact ⟨q,hq,fun α => hv _ (hq' α)⟩

end Chowla.OrbitReduction
