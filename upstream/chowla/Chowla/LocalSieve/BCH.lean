module

public import Chowla.LocalSieve.Cover
public import OAI.Combinatorics.Progressions.Estimates.ImageRepresentatives
public import OAI.Combinatorics.Progressions.Nilpotent.BCHSmoothPartitionBudget
import Mathlib.Tactic.Positivity

/-! # A uniform trajectory theorem on rational BCH nilmanifolds

The bounded representatives theorem supplies the coordinate box.
The quotient projection is Lipschitz there with the quantitative
constant from the BCH metric estimates. These two inputs furnish a
finite code with the required size bound.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

/-- Uniformity in the dimension and the coefficient, lattice and
inverse-radius bounds. The exponent depends only on the step and the
fixed exponent in the inverse-radius bound. -/
theorem bch_code (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l H : ℕ) (u r : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (H : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      0 < r → 1/r ≤ Real.exp ((u+2)^a) →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      Code (dist : X → X → ℝ) (Real.exp ((u+D)^D)) (2*r) := by
  obtain ⟨C₀,hC₀,hrep⟩ := exists_realification_representatives_exp_bound s
  obtain ⟨C,hC,hbudget⟩ := exists_bch_partition_input_exp_bound s a C₀ hC₀
  refine ⟨C+5,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l H u r hl hin hout hc hu hd hH hl' hr hri
  let := realificationQuotientMetricSpace e Γ l hl hout
  let B : ℝ≥0 := ⟨Real.exp ((u + C₀)^C₀), Real.exp_nonneg _⟩
  let K := bchBoxMetricConstant s (Fintype.card ι) H B
  let G := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)
  let Λ := Γ.map NilpotentLieBCHGroup.realificationHom
  let φ := basisHomeomorph (hnil := realification_lowerCentralSeries_eq_bot hnil) (e.baseChange ℝ)
  let f : (ι → ℝ) → G ⧸ Λ := fun v => QuotientGroup.mk (φ.symm v)
  have hB : 1 ≤ B := Real.one_le_exp (by positivity)
  have hf : LipschitzOnWith K f {v | ∀ i, |v i| ≤ B} :=
    lipschitzOn_quotient_basisHomeomorph_symm_box (e.baseChange ℝ) (lieStructureConstants e)
      (fun i j k => (realLieBasis_structure e i j k).symm) hc Λ
      (realification_subgroup_closed_discrete e Γ l hl hout).1 B hB
  have hcov : ∀ x, ∃ v : ι → ℝ, (∀ i, |v i| ≤ B) ∧ f v = x := by
    intro x
    induction x using Quotient.inductionOn with
    | h g =>
      obtain ⟨z,hz,γ,hγ,hg⟩ := hrep e hnil Γ l H u hl hin hc hu hd hH hl' g
      refine ⟨φ z,hz,?_⟩
      unfold f
      rw [Homeomorph.symm_apply_apply, hg]
      exact (quotient_mk_mul_mem Λ z ⟨γ,hγ⟩).symm
  obtain ⟨hb,hk,hri'⟩ := hbudget (Fintype.card ι) H u hu hd hH
  exact code_of_box f (Real.exp_pos _) hr hf hcov hC hu hd hb hk (hri.trans hri')

/-- The large sieve comparison for every trajectory on a realified
nilmanifold. The same numerical threshold works for all manifolds with
the indicated bounds. -/
theorem bch_uniform (s a : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), 200^4 ≤ P → 2 ≤ H₀ → H₀ ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → 8*(Q : ℝ)*T ≤ Real.exp ((u+2)^a) →
      Room P H₀ Q (Real.exp ((u+D)^D)) T →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_code s a
  refine ⟨D,hD,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hP h₀ hp hh hQ hT hi hs
  let := realificationQuotientMetricSpace e Γ l hl hout
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have c := h e hnil Γ l Ht u (1/(8*(Q : ℝ)*T)) hl hin hout hc hu hd hHt hl'
    (by positivity) (by simpa only [one_div,inv_inv] using hi)
  exact uniform_of_code hP h₀ hp hh hQ hT hs c

end Chowla.LocalSieve
