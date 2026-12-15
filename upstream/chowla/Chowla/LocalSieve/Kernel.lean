module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A finite dual large sieve estimate

A square of side twice the length gives a triangular majorant for the
interval. The scalar product on this square is the nonnegative square
of a geometric sum, so a uniform row sum bound suffices.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The nonnegative kernel obtained by averaging on a square. -/
def kernel (m : ℕ) (x y : ℂ) : ℝ :=
  ‖∑ k ∈ range m, (x * conj y)^k‖^2

theorem kernel_nonneg (m : ℕ) (x y : ℂ) : 0 ≤ kernel m x y := sq_nonneg _

theorem kernel_symm (m : ℕ) (x y : ℂ) : kernel m x y = kernel m y x := by
  unfold kernel
  rw [← Complex.norm_conj (∑ k ∈ range m, (x * conj y)^k)]
  simp only [map_sum, map_pow, map_mul, starRingEnd_self_apply, mul_comm (conj x)]

variable {ι : Type*} [Fintype ι]

private def wave (z c : ι → ℂ) (u : ℕ × ℕ) : ℂ :=
  ∑ i, c i * (z i)^u.1 * conj ((z i)^u.2)

private theorem square_expand (c : ι → ℂ) :
    ‖∑ i, c i‖^2 = ∑ a : ι × ι, (c a.1 * conj (c a.2)).re := by
  rw [Fintype.sum_prod_type]
  simp only [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private theorem grid_eq (m : ℕ) (z c : ι → ℂ) :
    ∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2 =
      ∑ i, ∑ j, (c i * conj (c j)).re * kernel m (z i) (z j) := by
  simp only [wave, square_expand]
  rw [sum_comm, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let w := z i * conj (z j)
  have h : ∀ k l : ℕ,
      (c i * (z i)^k * conj ((z i)^l)) * conj (c j * (z j)^k * conj ((z j)^l)) =
        c i * conj (c j) * (w^k * conj (w^l)) := by
    intro k l
    simp only [w, map_mul, map_pow, mul_pow, starRingEnd_self_apply]
    ring
  rw [sum_product]
  simp only [h, ← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
  rw [Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.normSq_eq_norm_sq]
  rfl

private theorem grid_lower (N : ℕ) (z c : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    (N : ℝ) * (∑ n ∈ range N, ‖∑ i, c i * z i^n‖^2) ≤
      ∑ u ∈ range (2*N) ×ˢ range (2*N), ‖wave z c u‖^2 := by
  let f : ℕ × ℕ → ℕ × ℕ := fun u => (u.1 + u.2,u.2)
  have hi : Function.Injective f := by
    rintro ⟨n,l⟩ ⟨n',l'⟩ h
    obtain ⟨he, rfl⟩ := Prod.mk.inj h
    exact Prod.ext (Nat.add_right_cancel he) rfl
  have hs : (range N ×ˢ range N).image f ⊆ range (2*N) ×ˢ range (2*N) := by
    intro u hu
    obtain ⟨⟨n,l⟩,hnl,rfl⟩ := mem_image.mp hu
    have hn : n < N := mem_range.mp (mem_product.mp hnl).1
    have hl : l < N := mem_range.mp (mem_product.mp hnl).2
    simp only [f, mem_product, mem_range]
    omega
  have he (n l : ℕ) : wave z c (f (n,l)) = ∑ i, c i * z i^n := by
    refine sum_congr rfl fun i _ => ?_
    change c i * z i^(n+l) * conj (z i^l) = _
    rw [pow_add, ← mul_assoc, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_pow, hz, one_pow, one_pow, Complex.ofReal_one, mul_one]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs
    (f := fun u => ‖wave z c u‖^2) (fun _ _ _ => sq_nonneg _))
  rw [sum_image hi.injOn, sum_product, mul_sum]
  simp only [he, sum_const, card_range, nsmul_eq_mul, le_refl]

private theorem grid_upper (m : ℕ) (z c : ι → ℂ) (A : ℝ)
    (hA : ∀ i, (∑ j, kernel m (z i) (z j)) ≤ A) :
    (∑ u ∈ range m ×ˢ range m, ‖wave z c u‖^2) ≤ A * ∑ i, ‖c i‖^2 := by
  let f (i j : ι) := ‖c i‖^2 * kernel m (z i) (z j)
  have h (i j : ι) :
      2 * ((c i * conj (c j)).re * kernel m (z i) (z j)) ≤ f i j + f j i := by
    have he := Complex.re_le_norm (c i * conj (c j))
    rw [norm_mul, Complex.norm_conj] at he
    unfold f
    rw [kernel_symm m (z j) (z i), ← add_mul, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (kernel_nonneg ..)
    nlinarith only [he, sq_nonneg (‖c i‖ - ‖c j‖)]
  have hu : ∑ i, ∑ j, f i j ≤ A * ∑ i, ‖c i‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold f
    rw [← mul_sum, mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA i) (sq_nonneg _)
  have hc := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))
  simp only [← mul_sum, sum_add_distrib] at hc
  rw [sum_comm (f := fun i j => f j i)] at hc
  rw [grid_eq]
  linarith only [hc,hu]

/-- Duality for the finite matrix of powers. -/
theorem large_sieve_of_kernel {N : ℕ} (hN : 0 < N) (z : ι → ℂ) (hz : ∀ i, ‖z i‖ = 1)
    {A : ℝ} (hA₀ : 0 ≤ A) (hA : ∀ i, (∑ j, kernel (2*N) (z i) (z j)) ≤ (N : ℝ)*A)
    (f : ℕ → ℂ) :
    (∑ i, ‖∑ n ∈ range N, f n * z i^n‖^2) ≤ A * ∑ n ∈ range N, ‖f n‖^2 := by
  let u := fun i => ∑ n ∈ range N, f n * z i^n
  let S := ∑ i, ‖u i‖^2
  let c := fun i => conj (u i)
  let g := fun n : ℕ => ∑ i, c i * z i^n
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have he : (S : ℂ) = ∑ n ∈ range N, f n * g n := by
    unfold S
    rw [Complex.ofReal_sum]
    simp only [g,mul_sum]
    rw [sum_comm (s := range N)]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    change (∑ n ∈ range N, f n * z i^n) * c i = _
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hg : (∑ n ∈ range N, ‖g n‖^2) ≤ A*S := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
    rw [← mul_assoc]
    have h := (grid_lower N z c hz).trans (grid_upper (2*N) z c _ hA)
    simpa only [c, Complex.norm_conj] using h
  have hh : S ≤ ∑ n ∈ range N, ‖f n‖ * ‖g n‖ := by
    rw [← abs_of_nonneg hs, ← Real.norm_eq_abs, ← Complex.norm_real, he]
    exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun _ _ => norm_mul _ _)
  change S ≤ _
  rcases hs.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg hA₀ (sum_nonneg fun _ _ => sq_nonneg _)
  apply le_of_mul_le_mul_right _ h
  calc
    S * S ≤ (∑ n ∈ range N, ‖f n‖ * ‖g n‖)^2 :=
      (sq S).symm.le.trans (pow_le_pow_left₀ hs hh _)
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ (fun n => ‖f n‖) (fun n => ‖g n‖)
    _ ≤ (∑ n ∈ range N, ‖f n‖^2) * (A*S) :=
      mul_le_mul_of_nonneg_left hg (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := by ring

end Chowla.LocalSieve
