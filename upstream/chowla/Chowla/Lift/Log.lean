module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring

/-! # A Taylor estimate for log on symmetric real intervals -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def partialLog : ℕ → ℝ → ℝ
  | 0, _ => 0
  | d+1, u => partialLog d u + (-1:ℝ)^d * u^(d+1) / (d+1:ℝ)

def remainder (d : ℕ) (u : ℝ) := Real.log (1+u) - partialLog d u

@[simp] theorem partial_zero (d : ℕ) : partialLog d 0 = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [partialLog,ih]

@[simp] theorem remainder_zero (d : ℕ) : remainder d 0 = 0 := by simp [remainder]

theorem remainder_deriv (d : ℕ) {u : ℝ} (hu : 0 < 1+u) :
    HasDerivAt (remainder d) ((-u)^d / (1+u)) u := by
  induction d with
  | zero =>
    have h := ((hasDerivAt_id' u).const_add (1:ℝ)).log hu.ne'
    show HasDerivAt (fun x => Real.log (1+x) - partialLog 0 x) _ _
    simpa [partialLog] using h
  | succ d ih =>
    have hdiff : remainder (d+1) = fun x =>
        remainder d x - (-1:ℝ)^d * x^(d+1) / (d+1:ℝ) := by
      funext x; unfold remainder; rw [partialLog,sub_add_eq_sub_sub]
    have h := (((hasDerivAt_id' u).pow (d+1)).const_mul ((-1:ℝ)^d)).div_const (d+1:ℝ)
    rw [hdiff]
    convert ih.sub h using 1
    simp only [Nat.cast_succ, Nat.add_sub_cancel]
    rw [pow_succ (-u),neg_pow]
    field_simp
    ring

theorem remainder_bound (d : ℕ) {u : ℝ} (hu : |u| ≤ 1/2) :
    |remainder d u| ≤ 2 * |u|^(d+1) := by
  let S := Set.Icc (-|u|) |u|
  have h1 (x) (hx : x ∈ S) : 0 < 1+x := by linarith [hx.1]
  have hd (x) (hx : x ∈ S) := (remainder_deriv d (h1 x hx)).hasDerivWithinAt (s := S)
  have hn (x) (hx : x ∈ S) : ‖(-x)^d / (1+x)‖ ≤ 2 * |u|^d := by
    rw [Real.norm_eq_abs,abs_div,abs_pow,abs_neg,abs_of_pos (h1 x hx),
      div_le_iff₀ (h1 x hx)]
    have hxu : |x| ≤ |u| := abs_le.mpr hx
    have hpow := pow_le_pow_left₀ (abs_nonneg x) hxu d
    have hhalf : 1/2 ≤ 1+x := by linarith [hx.1]
    linarith [mul_le_mul_of_nonneg_left hhalf (pow_nonneg (abs_nonneg u) d)]
  have h0 : 0 ∈ S := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have hu' : u ∈ S := abs_le.mp le_rfl
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hn (convex_Icc _ _) h0 hu'
  simpa only [remainder_zero,sub_zero,Real.norm_eq_abs,pow_succ,mul_assoc] using h

end Poly
end
end Chowla.Lift
