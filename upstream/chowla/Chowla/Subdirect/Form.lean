module

public import Chowla.Subdirect.Frame

/-! # The alternating form through the abelianization -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

/-- Linear section of the horizontal projection. -/
def lift (x : Fin F.k → ℚ) : L := ∑ i, x i • F.b (F.index i)

theorem index_ne_central (i : Fin F.k) : F.index i ≠ F.central :=
  fun h => i.isLt.ne (congrArg Fin.val h)

theorem index_injective : Function.Injective F.index :=
  fun _ _ h => Fin.ext (congrArg (fun i : Fin m => i.val) h)

theorem horizontal_lift (x : Fin F.k → ℚ) : F.horizontal (F.lift x) = x := by
  funext j
  change F.b.coord (F.index j) (F.lift x) = x j
  simp only [lift, map_sum, map_smul, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, F.index_injective.eq_iff, smul_eq_mul]
  simp

theorem vertical_lift (x : Fin F.k → ℚ) : F.vertical (F.lift x) = 0 := by
  simp [lift, vertical, F.index_ne_central]

theorem remainder_mem (x : L) : x - F.lift (F.horizontal x) ∈ comm L := by
  rw [← F.horizontal_kernel, LinearMap.mem_ker, map_sub, horizontal_lift, sub_self]

theorem bracket_right (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅x,F.lift (F.horizontal y)⁆ := by
  have h := F.vertical_on_layer (bracket_mem (n := 1) x (F.remainder_mem y))
  rw [lie_sub, map_sub, sub_eq_zero] at h
  exact h

theorem bracket_left (x y : L) :
    F.vertical ⁅x,y⁆ = F.vertical ⁅F.lift (F.horizontal x),y⁆ := by
  rw [← lie_skew x y, ← lie_skew (F.lift _) y, map_neg, map_neg, F.bracket_right y x]

/-- The rational array before the single common denominator is cleared. -/
def coeff (i j : Fin F.k) : ℚ := F.vertical ⁅F.b (F.index i), F.b (F.index j)⁆

theorem coeff_skew (i j : Fin F.k) : F.coeff i j = - F.coeff j i := by
  unfold coeff
  rw [← map_neg, lie_skew]

theorem coeff_formula (x y : L) :
    F.vertical ⁅x,y⁆ =
      ∑ j, (∑ i, F.coeff i j * F.horizontal x i) * F.horizontal y j := by
  rw [F.bracket_left x y, F.bracket_right _ y]
  simp only [lift, lie_sum, sum_lie, lie_smul, smul_lie, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul, coeff]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem coeff_nonzero : ∃ i j, F.coeff i j ≠ 0 := by
  by_contra! hn
  have h : comm L ≤ LinearMap.ker F.vertical := by
    apply comm_le
    intro x y
    rw [LinearMap.mem_ker, F.coeff_formula]
    simp [hn]
  have he : F.vertical (F.b F.central) = 0 := h F.vertical_mem
  exact one_ne_zero (F.vertical_self.symm.trans he)

end Frame
end Chowla.Subdirect
