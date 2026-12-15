module

public import Chowla.Bipartition.Coefficients
public import Chowla.Lift.Raw

/-! # Removing the integral horizontal transfer

The normalized polynomial is the homogeneous dilation by b followed by
right multiplication by the inverse of the horizontal polynomial R.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

def normalVector (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) :
    ℕ → ι → ℝ :=
  fun n i => pad d (fun j => (b:ℝ) * v j i - R j i) n

def normalCenter [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) : ℕ → ℝ :=
  fun n => pad d (fun j => (b:ℝ)^2 * z j) n -
    collect d (fun j l => B.apply ((b:ℝ) • v j) (fun i => (R l i : ℝ))) n

theorem normalVector_eval (d b : ℕ) (v : ℕ → ι → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval (2*d) (normalVector d b v R) t =
      (b:ℝ) • vectorEval d v t - rightVector d 1 R t := by
  funext i
  simp only [normalVector,vectorEval,rightVector,rightEval,Nat.cast_one,div_one,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [eval_pad,eval_sub,eval_scale]

theorem right_unit_eval (d : ℕ) (R : ℕ → ι → ℤ) (t : ℝ) :
    vectorEval d (fun l i => (R l i : ℝ)) t = rightVector d 1 R t := by
  funext i
  simp only [vectorEval,rightVector,rightEval,Nat.cast_one,div_one]

theorem normalCenter_eval [Fintype ι] (B : Bracket ι) (d b : ℕ)
    (v : ℕ → ι → ℝ) (z : ℕ → ℝ) (R : ℕ → ι → ℤ) (t : ℝ) :
    coeffEval (2*d) (normalCenter B d b v z R) t =
      (b:ℝ)^2 * coeffEval d z t - B.apply ((b:ℝ) • vectorEval d v t)
        (rightVector d 1 R t) := by
  unfold normalCenter
  rw [eval_sub,eval_pad,eval_scale,
    eval_form B d (fun j => (b:ℝ) • v j) (fun l i => (R l i : ℝ))]
  have hx : vectorEval d (fun j => (b:ℝ) • v j) t = (b:ℝ) • vectorEval d v t := by
    funext i
    simp only [vectorEval,Pi.smul_apply,smul_eq_mul]
    rw [eval_scale]
  rw [hx,right_unit_eval]

end Chowla.Lift.Poly
