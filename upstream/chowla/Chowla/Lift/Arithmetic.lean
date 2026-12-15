module

public import Chowla.Lift.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.Int.Basic

/-! # Closing a scalar frequency loop -/

@[expose] public section

namespace Chowla.Lift

namespace Near
variable {x ε : ℝ}

/-- Small displacement forces an exact congruence for a rational point. -/
theorem exact_of_denom {b : ℕ} (hb : 0 < b) (hx : Near (b * x) 0)
    (h : Near x ε) (hsmall : b * ε < 1) : Near x 0 := by
  obtain ⟨j, hj⟩ := exact_iff.mp hx
  obtain ⟨k, hk⟩ := h
  have eq : j - (b : ℤ) * k = 0 := by
    apply int_eq_of_abs_lt
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ← hj, ← mul_sub,
      abs_mul, abs_of_nonneg (Nat.cast_nonneg b)]
    exact (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans_lt hsmall
  apply of_eq k
  rw [sub_eq_zero.mp eq, Int.cast_mul, Int.cast_natCast] at hj
  exact mul_left_cancel₀ (by positivity : (b : ℝ) ≠ 0) hj

theorem abs_le_of_small (h : Near x ε) (hsmall : |x| + ε < 1) : |x| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  have eq : k = 0 := by
    apply int_eq_of_abs_lt
    calc
      |(k : ℝ)| = |x + ((k : ℝ) - x)| := by congr 1; ring
      _ ≤ |x| + |(k : ℝ) - x| := abs_add_le _ _
      _ ≤ |x| + ε := by rw [abs_sub_comm]; exact add_le_add le_rfl hk
      _ < 1 := hsmall
  simpa [eq] using hk

/-- Rational approximation from a single nonzero return to the origin. -/
theorem approx {m : ℕ} (hm : 0 < m) (h : Near (m * x) ε) :
    ∃ a : ℚ, a.den ≤ m ∧ |x - a| ≤ ε := by
  obtain ⟨k, hk⟩ := h
  refine ⟨Rat.divInt k m, Nat.le_of_dvd hm (Int.natCast_dvd_natCast.mp
    (Rat.den_dvd k m)), ?_⟩
  rw [Rat.cast_divInt, Int.cast_natCast]
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (le_mul_of_one_le_left (abs_nonneg _) hm1).trans ?_
  rw [← abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    ← abs_mul, mul_sub, abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m),
    mul_div_cancel₀ _ (by positivity)]
  exact hk

theorem rat_den (a : ℚ) : (a.den : ℝ) * a = a.num := by
  have hd := a.den_pos
  rw [Rat.cast_def, mul_div_cancel₀ _ (by positivity)]

/-- The two components of a small displacement decouple after clearing denominators. -/
theorem split {a b : ℚ} {m n : ℕ} {y D : ℝ}
    (h : Near (m * x - n * y) ε)
    (hxy : |m * (x - a) - n * (y - b)| ≤ D)
    (hsmall : (a.den : ℝ) * b.den * (ε + D) < 1) :
    Near (m * (a : ℝ) - n * (b : ℝ)) 0 ∧ |m * (x - a) - n * (y - b)| ≤ ε := by
  let z : ℝ := m * (a : ℝ) - n * (b : ℝ)
  have hd1 : (1 : ℝ) ≤ a.den * (b.den : ℝ) := by
    exact_mod_cast Nat.mul_pos a.den_pos b.den_pos
  have hz : Near z 0 := by
    apply exact_of_denom (Nat.mul_pos a.den_pos b.den_pos) _ _ (ε := ε + D)
    · rw [Nat.cast_mul]
      exact hsmall
    · apply of_eq ((b.den : ℤ) * m * a.num - (a.den : ℤ) * n * b.num)
      push_cast
      simp only [← rat_den a, ← rat_den b, z]
      ring
    · have g := h.sub (of_abs hxy)
      convert g using 1
      dsimp [z]
      ring
  refine ⟨hz, ?_⟩
  have g : Near (m * (x - a) - n * (y - b)) ε := by
    have g := h.sub hz
    rw [add_zero] at g
    convert g using 1
    dsimp [z]
    ring
  apply g.abs_le_of_small
  have hD := (abs_nonneg _).trans hxy
  have hE := h.nonneg
  linarith [le_mul_of_one_le_left (add_nonneg hE hD) hd1]

/-- The denominator at one end of a rational edge divides the other denominator
when its own multiplier is coprime to it. -/
theorem den_dvd {a b : ℚ} {m n : ℕ}
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) (hm : m.Coprime a.den) :
    a.den ∣ b.den := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have hdiv : (a.den : ℤ) ∣ (m : ℤ) * a.num * b.den := by
    refine ⟨k * b.den + n * b.num, ?_⟩
    suffices hh : (m : ℝ) * a.num * b.den =
        (a.den : ℝ) * (k * b.den + n * (b.num : ℝ)) by exact_mod_cast hh
    rw [← rat_den a, ← rat_den b]
    linear_combination (a.den : ℝ) * b.den * hk
  apply (hm.mul_left a.reduced).symm.dvd_of_dvd_mul_left
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdiv

theorem num_unit (a : ℚ) : IsUnit (a.num : ZMod a.den) := by
  rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_nat_coprime, Int.natAbs_natCast]
  exact a.reduced.symm

/-- Integer congruence after the two denominators have been identified. -/
theorem numerator_eq {a b : ℚ} {m n t : ℕ} (ha : a.den = t) (hb : b.den = t)
    (h : Near (m * (a : ℝ) - n * (b : ℝ)) 0) :
    (b.num : ZMod t) * n = a.num * m := by
  obtain ⟨k, hk⟩ := exact_iff.mp h
  have h1 := rat_den a
  have h2 := rat_den b
  rw [ha] at h1
  rw [hb] at h2
  have he : a.num * (m : ℤ) - b.num * n = (t : ℤ) * k := by
    suffices hh : (a.num : ℝ) * m - b.num * n = (t : ℝ) * k by exact_mod_cast hh
    rw [← h1, ← h2]
    linear_combination (t : ℝ) * hk
  have he' := (ZMod.intCast_eq_intCast_iff_dvd_sub (b.num * n) (a.num * m) t).mpr ⟨k, he⟩
  push_cast at he'
  exact he'

end Near

end Chowla.Lift
