module

public import Chowla.OrbitReduction.Axis
public import OAI.Combinatorics.Progressions.Linear.BoundedAdaptedBasis
public import OAI.Combinatorics.Progressions.Nilpotent.BCHOuterGridChangeBasis
public import OAI.Combinatorics.Progressions.Estimates.RealifiedMultidegree

/-! # A common integral step along every adapted basis direction

When replacing the given rational basis by an adapted one, clear the finitely
many rational change-of-basis entries with one positive integer. Only the
inner grid of the input lattice is needed.
-/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.OrbitReduction

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
  {s d l : ℕ} (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L)
  (Γ : Subgroup F.Group)

def gridStep (b : Basis (Fin d) ℚ L) (l : ℕ) : ℕ :=
  l * arrayDenominator (fun ji : Fin d × ι => e.repr (b ji.1) ji.2)

theorem axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ), (⟨((n:ℚ) * (B:ℚ)) • b j⟩ : F.Group) ∈ Γ := by
  classical
  let q : Fin d × ι → ℚ := fun ji => e.repr (b ji.1) ji.2
  refine ⟨Nat.mul_pos hl (arrayDenominator_pos q),?_⟩
  intro j n
  apply (bchSubgroupCoordinates_repr e Γ _).mp
  apply hin
  refine ⟨fun i => n * clearedArray q (j,i),?_⟩
  funext i
  change e.equivFun (((n:ℚ) * ((l * arrayDenominator q : ℕ):ℚ)) • b j) i = _
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, Basis.equivFun_apply,
    Int.cast_mul, clearedArray_cast, Nat.cast_mul]
  change _ = l * ((n:ℚ) * ((arrayDenominator q:ℚ) * e.repr (b j) i))
  ring

theorem real_axes (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) :
    let B : ℝ := gridStep e b l
    0 < B ∧ ∀ (j : Fin d) (n : ℤ),
      (⟨((n:ℝ) * B) • (b.baseChange ℝ) j⟩ : F.realification.Group) ∈
        Γ.map NilpotentLieBCHGroup.realificationHom := by
  let B := gridStep e b l
  obtain ⟨hB,h⟩ := axes F e Γ hl hin b
  refine ⟨Nat.cast_pos.mpr hB, ?_⟩
  intro j n
  refine ⟨_, h j n, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change rationalLieInclusion (((n:ℚ) * (B:ℚ)) • b j) = ((n:ℝ) * (B:ℝ)) • (b.baseChange ℝ) j
  rw [map_smul, ← algebraMap_smul ℝ ((n:ℚ) * (B:ℚ))]
  simp only [map_mul, map_intCast, map_natCast, rationalLieInclusion_apply,
    Basis.baseChange_apply]

omit [Fintype ι] in
theorem real_layer (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) (k : ℕ) :
    (F.realLayer k).toSubmodule = Submodule.span ℝ ((b.baseChange ℝ) '' {j | k ≤ ω j}) := by
  change (F.layer k).baseChange ℝ = _
  rw [h, Submodule.baseChange_span, Set.image_image]
  congr 2
  funext j
  exact (Basis.baseChange_apply ℝ b j).symm

theorem grid_for_basis (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
    (b : Basis (Fin d) ℚ L) (ω : Fin d → ℕ) (hsort : Monotone ω)
    (h : ∀ k, F.layer k = Submodule.span ℚ (b '' {j | k ≤ ω j})) :
    Grid F.realification (b.baseChange ℝ) (Γ.map NilpotentLieBCHGroup.realificationHom)
      ω (gridStep e b l) := by
  obtain ⟨hB,hstep⟩ := real_axes F e Γ hl hin b
  refine ⟨hB,hsort,?_,?_,hstep⟩
  · intro j t
    change t • (b.baseChange ℝ) j ∈ (F.realLayer (ω j)).toSubmodule
    rw [real_layer F b ω h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,by simp,rfl⟩)
  · intro k j hj v hv
    change v ∈ (F.realLayer k).toSubmodule at hv
    rw [real_layer F b ω h, (b.baseChange ℝ).mem_span_image] at hv
    by_contra hne
    exact (not_le_of_gt hj) (hv (Finsupp.mem_support_iff.mpr hne))

theorem exists_grid (hl : 0 < l) (hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ) :
    ∃ (b : Basis (Fin (finrank ℚ L)) ℚ L) (ω : Fin (finrank ℚ L) → ℕ) (B : ℝ),
      Grid F.realification (b.baseChange ℝ)
        (Γ.map NilpotentLieBCHGroup.realificationHom) ω B := by
  let : FiniteDimensional ℚ L := Module.Finite.of_basis e
  obtain ⟨b,ω,hsort,_,h⟩ := F.exists_sorted_adapted_basis
  exact ⟨b,ω,_,grid_for_basis F e Γ hl hin b ω hsort h⟩

end Chowla.OrbitReduction
