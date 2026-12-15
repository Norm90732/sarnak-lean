/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import OAI.Combinatorics.Progressions.Geometry.CoordinateInjection
public import OAI.Combinatorics.Progressions.Linear.MatrixSupInverse

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

open scoped BigOperators

theorem clm_coordinateInjection_matrix {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : (κ → ℝ) →L[ℝ] (ι → ℝ)) (f : ι → κ) :
    A.comp (coordinateInjection f) =
      matrixSupCLM (fun row col => A (Pi.single (f col) 1) row) := by
  ext x row
  change A (coordinateInjection f x) row = _
  rw [coordinateInjection_apply, map_sum, Finset.sum_apply]
  change (∑ i, A (Pi.single (f i) (x i)) row) = ∑ i, A (Pi.single (f i) 1) row * x i
  apply Finset.sum_congr rfl
  intro i _
  have hs : Pi.single (f i) (x i) = (x i) • (Pi.single (f i) (1 : ℝ) : κ → ℝ) := by
    rw [← Pi.single_smul]
    simp
  rw [hs, map_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm]

end Erdos3

end

end OAI
