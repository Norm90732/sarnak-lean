module

public import Chowla.Direct.Moments

/-! # A direct estimate under a high moment hypothesis

A bounded-input detector can be applied to a truncated and rescaled
input. A single higher moment controls both the error in the correlation
and the error in the normalized Gowers norm.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Scalar homogeneity with the supported-cube normalization. -/
theorem finiteSupportGowersNorm_const_mul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype B] [DecidableEq B] {φ : A →+ B} {Q : Finset A}
    (hφ : ReflectsPairSums φ (Q : Set A)) (s : ℕ) (c : ℂ) (v : A → ℂ) :
    finiteSupportGowersNorm (s + 1) Q (fun x => c * v x) =
      ‖c‖ * finiteSupportGowersNorm (s + 1) Q v := by
  have he : imageExtension φ Q (fun x => c * v x) = fun y => c * imageExtension φ Q v y := by
    funext y
    by_cases hy : y ∈ φ '' (Q : Set A)
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [imageExtension_apply hφ.injOn _ hx, imageExtension_apply hφ.injOn _ hx]
    · rw [imageExtension_eq_zero _ hy, imageExtension_eq_zero _ hy, mul_zero]
  rw [finiteSupportGowersNorm_eq_restricted hφ, finiteSupportGowersNorm_eq_restricted hφ,
    restrictedGowersNorm, restrictedGowersNorm, restrictTo_imageExtension,
    restrictTo_imageExtension, he, gowersNorm_const_mul, mul_div_assoc]

/-- Signed correction which deletes all entries of modulus greater
than the cap. -/
noncomputable def correction (A : ℝ) (v : ℤ → ℂ) (x : ℤ) :=
  if ‖v x‖ ≤ A then 0 else -v x

theorem correction_moment {A R : ℝ} (hA : 1 ≤ A) (Q : Finset ℤ) (v : ℤ → ℂ)
    {k D : ℕ} (hm : (𝔼 x ∈ Q, ‖v x‖ ^ (D + k)) ≤ R * A ^ k)
    {j : ℕ} (hj : j ≠ 0) (hjD : j ≤ D) :
    (𝔼 x ∈ Q, ‖correction A v x‖ ^ j) ≤ R := by
  have hpos : 0 < A := zero_lt_one.trans_le hA
  apply le_of_mul_le_mul_right _ (pow_pos hpos k)
  rw [Finset.expect_mul]
  apply le_trans _ hm
  apply Finset.expect_le_expect
  intro x _
  unfold correction
  split_ifs with hx
  · rw [norm_zero, zero_pow hj, zero_mul]
    positivity
  · rw [norm_neg, pow_add]
    exact mul_le_mul (pow_le_pow_right₀ (hA.trans ((lt_of_not_ge hx).le)) hjD)
      (pow_le_pow_left₀ hpos.le ((lt_of_not_ge hx).le) k) (by positivity) (by positivity)


/-- Transfer a bounded detector to inputs controlled only in a higher
moment. The final error is independent of the length. -/
theorem detector_of_moment (s : ℕ) {M : ℕ} [NeZero M] (u v : ℤ → ℂ)
    {A ε δ η : ℝ} {k : ℕ} (hA : 1 ≤ A) (hε : 0 ≤ ε)
    (hu : ∀ x ∈ Finset.Ico 0 (M : ℤ), ‖u x‖ ≤ 1)
    (hm : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1) + k)) ≤
      ε ^ (2 ^ (s + 1)) * A ^ k)
    (hc : A * δ + ε ^ (2 ^ (s + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v u‖)
    (hdet : ∀ g : ℤ → ℂ, (∀ x ∈ Finset.Ico 0 (M : ℤ), ‖g x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) g u‖ →
      η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) g) :
    A * η ≤ finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  let Q := Finset.Ico 0 (M : ℤ)
  let t := correction A v
  let f (x : ℤ) := v x + t x
  let g (x : ℤ) := (A : ℂ)⁻¹ * f x
  have hpos : 0 < A := zero_lt_one.trans_le hA
  have hscale : ‖(A : ℂ)⁻¹‖ = A⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hg (x) (_hx : x ∈ Q) : ‖g x‖ ≤ 1 := by
    unfold g
    rw [norm_mul, hscale, inv_mul_le_iff₀ hpos, mul_one]
    unfold f t correction
    split_ifs with h
    · simpa using h
    · simpa using hpos.le
  have ht : ‖finiteCorrelation Q t u‖ ≤ ε ^ (2 ^ (s + 1)) := by
    have h1 := correction_moment hA Q v hm (one_ne_zero : (1 : ℕ) ≠ 0) Nat.one_le_two_pow
    simp only [pow_one] at h1
    apply le_trans _ h1
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul, norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu x hx)
  have he : finiteCorrelation Q v u = finiteCorrelation Q f u - finiteCorrelation Q t u := by
    simp only [finiteCorrelation, f, add_mul, Finset.expect_add_distrib, add_sub_cancel_right]
  have hc' : δ ≤ ‖finiteCorrelation Q g u‖ := by
    have hcg : finiteCorrelation Q g u = (A : ℂ)⁻¹ * finiteCorrelation Q f u := by
      simp only [finiteCorrelation, g, mul_assoc, Finset.mul_expect]
    rw [hcg, norm_mul, hscale, le_inv_mul_iff₀ hpos]
    rw [he] at hc
    linarith [norm_sub_le (finiteCorrelation Q f u) (finiteCorrelation Q t u)]
  have hdet' := hdet g hg hc'
  have hφ := integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  rw [finiteSupportGowersNorm_const_mul hφ s (A : ℂ)⁻¹ f, hscale, le_inv_mul_iff₀ hpos] at hdet'
  have ht' : finiteSupportGowersNorm (s + 1) Q t ≤ 2 * ε :=
    finiteSupportGowersNorm_le_of_moment s t hε
      (correction_moment hA Q v hm (pow_ne_zero _ (by decide)) le_rfl)
  exact hdet'.trans ((finiteSupportGowersNorm_add_of_embedding hφ s v t).trans
    (add_le_add le_rfl ht'))

end Chowla.Direct
