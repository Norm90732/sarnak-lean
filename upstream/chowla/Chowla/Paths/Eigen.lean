module

public import Chowla.Paths.Form
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt

/-! # A normalized eigenbasis for finite kernels -/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w : ℝ} {T : α → α → ℝ}

omit [DecidableEq α] in
theorem basis_scale {f g : α → ℝ} (hw : 0 < w) :
    w * (∑ x, f x / Real.sqrt w * (g x / Real.sqrt w)) = ∑ x, f x * g x := by
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [div_mul_div_comm, ← sq, Real.sq_sqrt hw.le, mul_div_cancel₀ _ hw.ne']

/-- Rescale the columns of the orthogonal matrix of the real symmetric
matrix with entries wT(x,y). -/
def frameOfSymmetric (hw : 0 < w) (hs : ∀ x y, T x y = T y x) : Frame w T := by
  let A : Matrix α α ℝ := Matrix.of (fun x y => w * T x y)
  have hA : A.IsHermitian := by
    apply Matrix.ext
    intro x y
    simp [A, hs y x]
  let U := hA.eigenvectorUnitary
  let u : α → α → ℝ := fun i x => (U : Matrix α α ℝ) x i
  refine ⟨fun i x => u i x / Real.sqrt w, hA.eigenvalues, ?_, ?_, ?_⟩
  · intro i j
    unfold dot avg
    rw [basis_scale hw]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i j
    rw [basis_scale hw (f := fun k => u k i) (g := fun k => u k j)]
    have h := congrArg (fun A : Matrix α α ℝ => A i j) (Unitary.coe_mul_star_self U)
    change ((U : Matrix α α ℝ) * star (U : Matrix α α ℝ)) i j = (1 : Matrix α α ℝ) i j at h
    simpa only [Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply] using h
  · intro i x
    have he : (∑ y, w * T x y * u i y) = hA.eigenvalues i * u i x :=
      congrFun (hA.mulVec_eigenvectorBasis i) x
    unfold step avg
    simp only [← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum, ← mul_assoc, he]

end Chowla.Paths
