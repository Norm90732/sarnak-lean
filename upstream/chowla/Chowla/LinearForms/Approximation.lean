module

public import Chowla.LinearForms.Comparison

/-! # A finite comparison with two Fourier approximations

The model for the prime weight and both finite Fourier sums are parameters.
The first approximation is uniform on the prime window, with arbitrary
real frequencies allowed there. The second uses field characters with a
mean absolute error over the field. All normalization factors are explicit.
-/

@[expose] public section
set_option autoImplicit false

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- Sum a finite set of test estimates, charging the mean absolute error
    of the approximation against a bounded observable. -/
theorem finite_test_bound {X I : Type*} [Fintype I] (Q : Finset X)
    (z : X → ℂ) (hz : ∀ x, ‖z x‖ ≤ 1) (w : X → ℂ) (a : I → ℂ) (E : I → X → ℂ)
    {t B : ℝ} (ht : 0 ≤ t) (hE : ∀ i, t * ‖𝔼 x ∈ Q, E i x * z x‖ ≤ B)
    (err : X → ℝ) (he : ∀ x ∈ Q, ‖w x - ∑ i, a i * E i x‖ ≤ err x) :
    t * ‖𝔼 x ∈ Q, w x * z x‖ ≤ (∑ i, ‖a i‖) * B + t * 𝔼 x ∈ Q, err x := by
  let v := fun x => ∑ i, a i * E i x
  have hlin : (𝔼 x ∈ Q, v x * z x) = ∑ i, a i * (𝔼 x ∈ Q, E i x * z x) := by
    simp only [v, Finset.sum_mul, mul_assoc, Finset.expect_sum_comm, Finset.mul_expect]
  have hmain : t * ‖𝔼 x ∈ Q, v x * z x‖ ≤ (∑ i, ‖a i‖) * B := by
    rw [hlin, Finset.sum_mul]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ht).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [norm_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hE i) (norm_nonneg _)
  have herr : ‖𝔼 x ∈ Q, (w x - v x) * z x‖ ≤ 𝔼 x ∈ Q, err x := by
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le_expect
    intro x hx
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz x)).trans (he x hx)
  have hsplit : (𝔼 x ∈ Q, w x * z x) =
      (𝔼 x ∈ Q, v x * z x) + (𝔼 x ∈ Q, (w x - v x) * z x) := by
    simp_rw [sub_mul, Finset.expect_sub_distrib, add_sub_cancel]
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) ht).trans ?_
  rw [mul_add]
  exact add_le_add hmain (mul_le_mul_of_nonneg_left herr ht)

section Sample

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The starting word and its shifted copies, averaged on T. -/
noncomputable def sample {k : ℕ} (h : Fin k → K) (T : Finset K)
    (θ f : K → ℂ) (g : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v ∈ T, (θ v * f v) * ∏ i, g i (v + h i * p)

omit [Fintype K] [DecidableEq K] in
theorem norm_sample_le {k : ℕ} (h : Fin k → K) {T : Finset K} {θ : K → ℂ}
    (hθ : IsFreimanPhase T θ) (f : K → ℂ) (g : Fin k → K → ℂ)
    (hf : ∀ x ∈ T, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) (p : K) :
    ‖sample h T θ f g p‖ ≤ 1 := by
  by_cases hT : T.Nonempty
  · apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le hT
    intro v hv
    rw [norm_mul, norm_mul, hθ.unit v hv, one_mul, norm_prod]
    apply (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hf v hv)).trans
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hg i _)
  · simp [sample, Finset.not_nonempty_iff_eq_empty.mp hT]

/-- Compare a weight W to a model M on S in the sampled progression.
    The coefficients a approximate the external factor A on S. The
    coefficients b approximate the entire zero-extended model A M.
    The difference W − M may take arbitrarily large values. -/
theorem sampled_comparison {I J : Type*} [Fintype I] [Fintype J]
    {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0) (S T : Finset K)
    {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hf : ∀ x ∈ T, ‖f x‖ ≤ 1)
    (hg : ∀ i x, ‖g i x‖ ≤ 1) (W M A : K → ℂ)
    (a : I → ℂ) (χ : I → K → ℂ) (hχ : ∀ i, IsFreimanPhase S (χ i))
    (b : J → ℂ) (ψ : J → K → ℂ) (hψ : ∀ j x y, ψ j (x + y) = ψ j x * ψ j y)
    (hu : ∀ j x, ‖ψ j x‖ = 1)
    {ε : ℝ} (hA : ∀ p ∈ S, ‖A p - ∑ i, a i * χ i p‖ ≤ ε) :
    (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
      ‖𝔼 p ∈ S, A p * W p * sample h T θ f g p‖ ≤
      ((∑ i, ‖a i‖) * restrictedGowersNorm (k + 1) S (fun p => W p - M p) +
        (S.card : ℝ) / Fintype.card K * ((T.card : ℝ) / Fintype.card K) *
          (ε * 𝔼 p ∈ S, ‖W p - M p‖)) +
      ((∑ j, ‖b j‖) * restrictedGowersNorm s T f +
        (T.card : ℝ) / Fintype.card K *
          𝔼 p, ‖restrictTo S (fun x => A x * M x) p - ∑ j, b j * ψ j p‖) := by
  let z := sample h T θ f g
  have hz : ∀ p, ‖z p‖ ≤ 1 := norm_sample_le h hθ f g hf hg
  let d := (S.card : ℝ) / Fintype.card K
  let e := (T.card : ℝ) / Fintype.card K
  have hd : 0 ≤ d := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have he : 0 ≤ e := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let D := fun p => W p - M p
  let R := fun p => A p * M p
  have h₁ (i : I) : d * e * ‖𝔼 p ∈ S, χ i p * D p * z p‖ ≤
      restrictedGowersNorm (k + 1) S D := by
    have hθf (x : K) (hx : x ∈ T) : ‖θ x * f x‖ ≤ 1 := by
      rw [norm_mul, hθ.unit x hx, one_mul]
      exact hf x hx
    simpa only [z, sample, d, e, Finset.mul_expect] using
      prime_window_bound hk h T (hχ i) D (fun x => θ x * f x) g hθf hg
  have h₂ (j : J) : e * ‖𝔼 p, ψ j p * z p‖ ≤ restrictedGowersNorm s T f := by
    simpa only [z, sample, e, Finset.mul_expect] using
      character_window_bound hk hs hks h hn (ψ j) (hψ j) (hu j) hθ f g hg
  have herr (p : K) (hp : p ∈ S) :
      ‖A p * D p - ∑ i, a i * (χ i p * D p)‖ ≤ ε * ‖D p‖ := by
    simp only [← mul_assoc, ← Finset.sum_mul, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hA p hp) (norm_nonneg _)
  have hfirst := finite_test_bound S z hz (fun p => A p * D p) a
    (fun i p => χ i p * D p) (mul_nonneg hd he) h₁ (fun p => ε * ‖D p‖) herr
  rw [← Finset.mul_expect] at hfirst
  have hsecond := finite_test_bound Finset.univ z hz (restrictTo S R) b ψ he h₂
    (fun p => ‖restrictTo S R p - ∑ j, b j * ψ j p‖) (fun _ _ => le_rfl)
  rw [expect_restrict_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
    ← mul_assoc, mul_comm e] at hsecond
  have hsplit : (𝔼 p ∈ S, A p * W p * z p) =
      (𝔼 p ∈ S, A p * D p * z p) + (𝔼 p ∈ S, R p * z p) := by
    rw [← Finset.expect_add_distrib]
    apply Finset.expect_congr rfl
    intro p _
    unfold D R
    ring
  rw [hsplit]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hd he)).trans ?_
  rw [mul_add]
  exact add_le_add hfirst hsecond

end Sample

end Chowla.LinearForms
