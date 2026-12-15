module

public import Chowla.Lift.Interpolate

/-! # Rigidity of an integral polynomial on a long interval -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {p : ℝ[X]} {d i : ℕ} {c R K B : ℝ}

/-- If B^i clears each coefficient of positive order i, a bounded polynomial
on an interval of length much larger than BK is constant. -/
theorem const_of_clear (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) : p.natDegree = 0 := by
  have hr' := (lt_div_iff₀' hB).mpr hr
  have h1 := (le_max_left _ _).trans_lt hr'
  have hR := (mul_pos hB (zero_lt_one.trans_le (le_max_left _ _))).trans hr
  by_contra hne
  have hp : p ≠ 0 := by
    rintro rfl
    exact hne natDegree_zero
  have hn : 1 ≤ p.natDegree := Nat.pos_of_ne_zero hne
  obtain ⟨z,hz⟩ := hc p.natDegree hn hd
  have hz0 : z ≠ 0 := by
    intro he
    rw [he,Int.cast_zero] at hz
    exact mul_ne_zero (leadingCoeff_ne_zero.mpr hp) (pow_ne_zero _ hB.ne') hz
  have hz1 : (1:ℝ) ≤ |(z:ℝ)| := by
    have h1 : (1:ℤ) ≤ |z| := by simpa using Int.add_one_le_of_lt (abs_pos.mpr hz0)
    exact_mod_cast h1
  rw [← hz,abs_mul,abs_of_pos (pow_pos hB _)] at hz1
  have hu := translated_bound hd hR h hd
  rw [coeff_taylor_natDegree, ← coeff_natDegree] at hu
  have hlt := (le_max_right _ _).trans_lt hr'
  exact hlt.not_ge (calc
    R/B ≤ (R/B)^p.natDegree := by
      simpa only [pow_one] using pow_le_pow_right₀ h1.le hn
    _ ≤ |p.coeff p.natDegree| * B^p.natDegree * (R/B)^p.natDegree :=
      le_mul_of_one_le_left (by positivity) hz1
    _ = |p.coeff p.natDegree| * R^p.natDegree := by rw [div_pow]; field_simp
    _ ≤ _ := hu)

theorem pos_coeff_zero (hd : p.natDegree ≤ d) (hB : 0 < B)
    (hc : ∀ i, 0 < i → i ≤ d → ∃ z : ℤ, p.coeff i * B^i = z)
    (h : ∀ t : ℝ, |t-c| ≤ R → |p.eval t| ≤ K)
    (hr : B * max 1 (interpolation d * K) < R) (hi : 0 < i) :
    p.coeff i = 0 :=
  coeff_eq_zero_of_natDegree_lt ((const_of_clear hd hB hc h hr).trans_lt hi)

end Poly
end
end Chowla.Lift
