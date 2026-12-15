module

public import Chowla.Forbidden.Statement
public import OAI.Combinatorics.Progressions.Nilpotent.LinearBCHAbelian

/-! # The projected polynomial identity in a horizontal direction -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair Subdirect
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

private lemma substitute_real {V : Type*} [AddCommGroup V] [Module ℚ V] [Module ℝ V]
    [IsScalarTower ℚ ℝ V] (a b : ℚ) (t : ℝ) (P : VectorPolynomial Unit ℚ V) :
    eval₂ (fun _ => t) (substitute (lin a b) P) =
      eval₂ (fun _ => (a:ℝ) + (b:ℝ)*t) P := by
  have he :
      (fun i => MvPolynomial.aeval (fun _ : Unit => t) (lin a b i)) =
      (fun _ : Unit => (a:ℝ) + (b:ℝ)*t) := by
    funext i
    simp [lin]
  rw [← he]
  induction P using TensorProduct.inductionOn with
  | tmul q v =>
    simp only [substitute_tmul,eval₂_tmul]
    rw [MvPolynomial.comp_aeval_apply]
  | add P Q hP hQ => simp only [map_add,hP,hQ]

variable {s d b q : ℕ} {G : Geometry s d} {i : Bool}
  {χ : G.L →ₗ[ℚ] ℚ} {g E B V : JointPath G} {T : Nil G}
  {K : LieSubalgebra ℚ (Bool → G.L)}

def component {L : Type*} [LieRing L] [LieAlgebra ℚ L] (i : Bool)
    (χ : L →ₗ[ℚ] ℚ) : (ℝ ⊗[ℚ] (Bool → L)) →ₗ[ℝ] ℝ :=
  (realForm χ).comp (realificationLieHom (liePiEval (M:=fun _ : Bool => L) i)).toLinearMap

def value (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) : ℝ :=
  component i χ (eval₂ (fun _ => t) g.coord.val)

lemma aligned_value (a : Aligned G g i b q T) (χ : G.L →ₗ[ℚ] ℚ) (t : ℝ) :
    value i χ g (t-b) = orbit χ T (q*t) := by
  unfold value component
  rw [LinearMap.comp_apply,← eval₂_map]
  unfold Aligned at a
  rw [a]
  rw [pull_log,substitute_real]
  push_cast
  rw [show (q:ℝ)*b + q*(t-b) = q*t by ring]
  rfl

lemma value_mul (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (i : Bool) (g g' : JointPath G) (t : ℝ) :
    value i χ (g*g') t = value i χ g t + value i χ g' t := by
  let F := (square G).filtration.realification
  let φ := (F.polynomialOrbitRealEval wt (fun _ : Unit => t)).comp
    (F.polynomialOrbitCoordinates wt).symm.toMonoidHom
  have hl : ∀ x y : ℝ ⊗[ℚ] (Bool → G.L), (component i χ).restrictScalars ℚ ⁅x,y⁆ = 0 := by
    intro x y
    change realForm χ (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) ⁅x,y⁆) = 0
    rw [LieHom.map_lie,realForm_lie hχ]
  change component i χ (φ (g*g')).coord =
    component i χ (φ g).coord + component i χ (φ g').coord
  rw [map_mul]
  exact linearMap_lieBCH_eq_add _ hl hs _ _

lemma vanishes (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
    (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (hb : Inside (square G) K B) (t : ℝ) : value i χ B t = 0 :=
  hk _ (eval₂_mem_of_coefficients (realificationLieSubalgebra K).toSubmodule
    B.coord.val hb (fun _ : Unit => t))

/-- Moving the grid by an arbitrary integer leaves its denominator unchanged. -/
lemma translate_grid {m : ℕ}
    (hg : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V)
    (b : ℕ) (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) :
    ∃ V' : JointPath G, (square G).filtration.PolynomialRationalGrid (square G).basis wt m V' ∧
      ∀ t : ℝ, value i χ V (t-b) = value i χ V' t := by
  refine ⟨pull (square G).filtration.realification (-(b:ℚ)) 1 V,?_,?_⟩
  · simpa using back_grid (square G).filtration (square G).basis (b:ℤ) 1 one_pos m V hg
  intro t
  rw [value,value,pull_log,substitute_real]
  simp only [Rat.cast_neg,Rat.cast_natCast,Rat.cast_one,one_mul,sub_eq_add_neg,
    add_comm (-(b:ℝ)) t]

/-- The projected comparison is the sum of a local slow term and a rational
polynomial on the global cofactor coordinate. -/
theorem decomposition (hs : 1 ≤ s) (hχ : Subdirect.Horizontal χ)
    (hk : ∀ x ∈ realificationLieSubalgebra K, Subdirect.realForm χ
      (realificationLieHom (liePiEval (M:=fun _ : Bool => G.L) i) x) = 0)
    (he : E*B*V = g) (hB : Inside (square G) K B)
    (ha : Aligned G g i b q T) (t : ℝ) :
    orbit χ T (q*t) = value i χ E (t-b) + value i χ V (t-b) := by
  rw [← aligned_value ha,← he,value_mul hs hχ,value_mul hs hχ,vanishes hk hB,add_zero]

lemma value_sum (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (g : JointPath G) (t : ℝ) :
    value i χ g t =
      ∑ n ∈ range (s+1), component i χ
        (coefficients g.coord.val (Finsupp.single () n)) * t^n := by
  have hg : DegreeLE wt s g.coord.val :=
    (((square G).filtration.realification.polynomialOrbitCoordinates wt).symm g).degreeLE
  conv_lhs => rw [value,OrbitNet.univariate_sum _ hg]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [map_sum,eval₂_monomial,map_smul,smul_eq_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finsupp.prod_single_index (by simp),mul_comm]

end Chowla.Forbidden
