/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

open scoped TensorProduct

theorem rationalMatrix_piScalarRight_baseChange
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℚ) (x : ℝ ⊗[ℚ] (J → ℚ)) :
    TensorProduct.piScalarRight ℚ ℝ ℝ I (A.mulVecLin.baseChange ℝ x) =
      (Matrix.mulVecLin (fun i j => (A i j : ℝ)))
        (TensorProduct.piScalarRight ℚ ℝ ℝ J x) := by
  classical
  induction x using TensorProduct.inductionOn with
  | tmul a v =>
    rw [LinearMap.baseChange_tmul]
    simp only [TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Rat.smul_def]
    funext i
    change ((∑ j, A i j * v j : ℚ) : ℝ) * a =
      ∑ j, (A i j : ℝ) * ((v j : ℝ) * a)
    simp only [Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]

end Erdos3

end

end OAI
