module

public import Chowla.Subdirect.RealGraph
public import Chowla.Subdirect.RealQuotient
public import Chowla.StepDrop.Statement
public import Chowla.OrbitNet.Coefficient
public import Chowla.PrimeTwist.ChartCoordinates

/-! # The projected logarithm of a polynomial orbit -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open Chowla.StepDrop Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {M : Type*} [AddCommGroup M] [Module ℚ M] [Module ℝ M]
  {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m N : ℕ}

theorem coeffEval_apply (χ : M →ₗ[ℝ] ℝ) (g : VectorPolynomial Unit ℚ M)
    (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (fun n => χ (coefficients g (Finsupp.single () n))) t =
      χ (eval (fun _ => t) g) := by
  conv_rhs => rw [Chowla.OrbitNet.univariate_sum _ hd]
  rw [coeffEval, ← Fin.sum_univ_eq_sum_range, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial,Finsupp.prod_single_index (by simp),map_rat_smul,
    Rat.smul_def,Rat.cast_pow,mul_comm]

variable (F : Frame L m) (φ : L ≃ₗ⁅ℚ⁆ L) (g : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

def orbitV (n : ℕ) : Fin F.k → ℝ :=
  F.realHorizontal (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

def orbitZ (n : ℕ) : ℝ :=
  F.realScalar (realificationLieHom φ.toLieHom (coefficients g (Finsupp.single () n)))

theorem orbitV_eval (hd : DegreeLE wt N g) (t : ℚ) :
    vectorEval N (orbitV F φ g) t =
      F.realHorizontal (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) := by
  funext i
  exact coeffEval_apply
    (((LinearMap.proj i).comp F.realHorizontal).comp (realificationLieHom φ.toLieHom).toLinearMap)
    g hd t

theorem orbitZ_eval (hd : DegreeLE wt N g) (t : ℚ) :
    coeffEval N (orbitZ F φ g) t =
      F.realScalar (realificationLieHom φ.toLieHom (eval (fun _ => t) g)) :=
  coeffEval_apply (F.realScalar.comp (realificationLieHom φ.toLieHom).toLinearMap) g hd t

end Chowla.Subdirect
