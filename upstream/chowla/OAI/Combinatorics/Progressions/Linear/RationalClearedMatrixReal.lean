/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import Mathlib.Basic.Real.Basic
public import OAI.Combinatorics.Progressions.Sampling.RationalSpanGrid

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

open scoped Classical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem matrixDenominator_mul_entry_real (S : Matrix ι κ ℚ) (i : ι) (j : κ) :
    (matrixDenominator S : ℝ) * (S i j : ℝ) = (clearedMatrix S i j : ℝ) := by
  classical
  have h : (clearedMatrix S i j : ℚ) = (matrixDenominator S : ℚ) * S i j :=
    congrFun (congrFun (clearedMatrix_cast S) i) j
  exact_mod_cast h.symm

theorem matrixDenominator_mul_entry_real_integral (S : Matrix ι κ ℚ) (i : ι) (j : κ) :
    ∃ z : ℤ, (matrixDenominator S : ℝ) * (S i j : ℝ) = (z : ℝ) :=
  ⟨clearedMatrix S i j, matrixDenominator_mul_entry_real S i j⟩

end Erdos3

end

end OAI
