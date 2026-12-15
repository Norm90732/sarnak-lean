module

public import Chowla.Subdirect.Form
public import Chowla.PrimeTwist.Bracket

/-! # A two-step quotient with an integral alternating form

The section, determinant clearing and factor of two use logarithmic
coordinates. In the group law the central cross term is exactly the
integral alternating form.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3 Chowla.PrimeTwist.Spectrum

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

namespace Frame

variable (F : Frame L m)

def array (ij : Fin F.k × Fin F.k) : ℚ := F.coeff ij.1 ij.2

def den : ℕ := arrayDenominator F.array

theorem den_pos : 0 < F.den := arrayDenominator_pos _

def entry (i j : Fin F.k) : ℤ := clearedArray F.array (i,j)

theorem entry_cast (i j : Fin F.k) :
    (F.entry i j : ℚ) = (F.den : ℚ) * F.coeff i j :=
  clearedArray_cast F.array (i,j)

def bracket : Chowla.PrimeTwist.Spectrum.Bracket (Fin F.k) where
  M := F.entry
  skew := by
    intro i j
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_neg, F.entry_cast, F.entry_cast, F.coeff_skew i j, mul_neg]
  nonzero := by
    obtain ⟨i,j,h⟩ := F.coeff_nonzero
    refine ⟨i,j,?_⟩
    have h₀ : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
    intro he
    exact mul_ne_zero h₀ h ((F.entry_cast i j).symm.trans (by rw [he,Int.cast_zero]))

def scalar : L →ₗ[ℚ] ℚ := (2 * (F.den : ℚ)) • F.vertical

def quotient : L →ₗ[ℚ] (Fin F.k → ℚ) × ℚ := F.horizontal.prod F.scalar

theorem scalar_apply (x : L) : F.scalar x = 2 * (F.den : ℚ) * F.vertical x := rfl

theorem scalar_bracket (x y : L) :
    F.scalar ⁅x,y⁆ =
      2 * ∑ j, (∑ i, (F.bracket.M i j : ℚ) * F.horizontal x i) * F.horizontal y j := by
  rw [F.scalar_apply, F.coeff_formula]
  simp only [bracket, F.entry_cast, mul_assoc, ← Finset.mul_sum]

theorem scalar_layer {x : L} (hx : x ∈ layer L 2) : F.scalar x = 0 := by
  rw [F.scalar_apply, F.vertical_on_layer hx, mul_zero]

theorem quotient_kills_third : (layer L 2).toSubmodule ≤ LinearMap.ker F.quotient := by
  intro x hx
  have hu := antitone_lowerCentralSeries ℚ L L (by decide : 1 ≤ 2) hx
  have hh : F.horizontal x = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact hu
  exact Prod.ext hh (F.scalar_layer hx)

theorem quotient_surjective : Function.Surjective F.quotient := by
  rintro ⟨x,t⟩
  let z := F.b F.central
  have hz : F.horizontal z = 0 := by
    rw [← LinearMap.mem_ker, F.horizontal_kernel]
    exact F.vertical_mem
  have hd : (F.den : ℚ) ≠ 0 := by exact_mod_cast F.den_pos.ne'
  let r : ℚ := t / (2 * F.den)
  refine ⟨F.lift x + r • z, Prod.ext ?_ ?_⟩
  · change F.horizontal (F.lift x + r • z) = x
    rw [map_add, F.horizontal_lift, map_smul, hz, smul_zero, add_zero]
  · change F.scalar (F.lift x + r • z) = t
    rw [F.scalar_apply, map_add, F.vertical_lift, map_smul, zero_add, smul_eq_mul]
    unfold z r
    rw [F.vertical_self, mul_one, mul_div_cancel₀ _ (by positivity : (2:ℚ) * F.den ≠ 0)]

end Frame
end Chowla.Subdirect
