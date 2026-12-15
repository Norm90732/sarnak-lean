module

public import Chowla.Lift.Scalar

/-! # Power margins for a bounded number of density losses -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Filter

variable {a b N δ A Q : ℝ} {n : ℕ}

/-- A finite loss A/δ^n still leaves an inverse power of the number of primes.
The threshold depends only on the fixed parameters A, a, b, n. -/
theorem eventually_shrink (ha : a*(n:ℝ) < b) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → N^(-a) ≤ δ →
      N^(-b) ≤ δ^n/A := by
  filter_upwards [eventually_gt_atTop 0,Paths.absorb
    (by linarith : -b < -a*(n:ℝ)) A] with N hN h
  intro δ _ hd
  rw [le_div_iff₀ hA,mul_comm]
  rw [Real.rpow_mul_natCast hN.le] at h
  exact h.trans (pow_le_pow_left₀ (by positivity) hd n)

theorem eventually_afford (ha : a*(n:ℝ) < 1) (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, ∀ δ Q : ℝ, 0 < δ → 0 < Q → N ≤ 3*Q →
      N^(-a) ≤ δ → A/δ^n ≤ Q := by
  filter_upwards [eventually_gt_atTop 0, eventually_shrink ha
    (by positivity : 0 < 3*A)] with N hN h
  intro δ Q hd _ hle hlo
  have h1 := h δ hd hlo
  rw [Real.rpow_neg_one, ← one_div,div_le_div_iff₀ hN (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)]
  linarith only [h1,mul_le_mul_of_nonneg_left hle (pow_nonneg hd.le n)]

theorem next_margin (ha : 0 < a) (n : ℕ) :
    0 < min densityGap (a/(n+1)) ∧ min densityGap (a/(n+1)) * n < a := by
  have hg : 0 < densityGap := by unfold densityGap; positivity
  have hp : 0 < a/(n+1) := by positivity
  refine ⟨lt_min hg hp,?_⟩
  have h := (le_div_iff₀ (by positivity : 0 < (n:ℝ)+1)).mp
    (min_le_right densityGap (a/(n+1)))
  linarith [lt_min hg hp]

theorem one_le_loss (hA : 1 ≤ A) (hd : 0 < δ) (hd' : δ ≤ 1) (n : ℕ) :
    1 ≤ A/δ^n := (one_le_div (by positivity)).mpr ((pow_le_one₀ hd.le hd').trans hA)

theorem density_pos (hN : 0 < N) (hd : N^(-a) ≤ δ) : 0 < δ :=
  (Real.rpow_pos_of_pos hN _).trans_le hd

theorem gap_mono (hN : 1 ≤ N) (ha : a ≤ b) (hd : N^(-a) ≤ δ) : N^(-b) ≤ δ :=
  (Real.rpow_le_rpow_of_exponent_le hN (neg_le_neg ha)).trans hd

end Poly
end
end Chowla.Lift
