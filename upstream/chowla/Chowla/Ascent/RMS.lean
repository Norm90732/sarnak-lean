module

public import Chowla.Entropy.Weighted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging conditional root mean square bounds -/

@[expose] public section
noncomputable section
open Finset Chowla.Entropy
namespace Chowla.Ascent

theorem weighted_rms {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E) :
    √(∑ i, p i * x i) ≤ K * √(∑ i, p i * y i) + E := by
  have htri := sqrt_weighted_triangle hp (fun i => K * √(y i)) (fun _ => 0) (fun _ => -E)
  simp only [sub_neg_eq_add, sub_zero, zero_add, mul_pow, Real.sq_sqrt (hy _)] at htri
  have h₁ : (∑ i, p i * (K^2 * y i)) = K^2 * ∑ i, p i * y i := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [h₁, ← sum_mul, hn, one_mul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK,
    Real.sqrt_sq hE] at htri
  refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hp i))) htri
  exact (Real.sq_sqrt (hx i)).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2)

theorem sqrt_add_four {x R : ℝ} (hx : 0 ≤ x) :
    √(x + 4 * √R) ≤ √x + 2 * √(√R) := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt hx,
    mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  linarith [show 0 ≤ 2 * √x * (2 * √(√R)) by positivity]

theorem weighted_rms_le {ι : Type*} [Fintype ι] {p x y : ι → ℝ} {K E c R : ℝ}
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hK : 0 ≤ K) (hE : 0 ≤ E)
    (h : ∀ i, √(x i) ≤ K * √(y i) + E)
    (hc : 0 ≤ c) (havg : (∑ i, p i * y i) ≤ c + 4 * √R) :
    √(∑ i, p i * x i) ≤ K * (√c + 2 * √(√R)) + E :=
  (weighted_rms hp hn hx hy hK hE h).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt havg).trans
      (sqrt_add_four hc)) hK) le_rfl)

end Chowla.Ascent
