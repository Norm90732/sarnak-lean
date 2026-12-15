module

public import Chowla.Levels.Blocks

/-! # Finite partial summation and estimates on an individual block -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

def corr (f a : Word) (s : Finset ℕ) : ℂ :=
  ∑ n ∈ s, f n * conj (a n)

theorem corr_add (f a b : Word) (s : Finset ℕ) :
    corr f (a+b) s = corr f a s + corr f b s := by
  simp [corr, mul_add, Finset.sum_add_distrib]

theorem corr_smul (f a : Word) (s : Finset ℕ) (t : ℝ) :
    corr f (t • a) s = t • corr f a s := by
  simp only [corr, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem continuous_corr (f : Word) (s : Finset ℕ) :
    Continuous (fun a : Word => corr f a s) := by
  unfold corr
  apply continuous_finsetSum
  intro n _
  fun_prop

theorem Waves.Scaled.corr_le {W : Waves} {a : Word} {k M : ℝ} (ha : W.Scaled k a)
    (hk : 0 ≤ k) {f : Word} {s : Finset ℕ}
    (h : ∀ x ∈ W.atoms, ‖corr f x s‖ ≤ M) :
    ‖corr f a s‖ ≤ k*M := by
  let C := {x : Word | ‖corr f x s‖ ≤ M}
  have hs : W.atoms ⊆ C := fun x hx => h x hx
  have hc : IsClosed C := isClosed_le (continuous_corr f s).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖corr f x s‖ ≤ M at hx
    change ‖corr f y s‖ ≤ M at hy
    change ‖corr f (u • x + v • y) s‖ ≤ M
    rw [corr_add, corr_smul, corr_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv,
      congrArg (fun t : ℝ => t * M) huv]
  obtain ⟨x,hx,rfl⟩ := ha
  have hh : ‖corr f x s‖ ≤ M := closedConvexHull_min hs hv hc hx
  rw [corr_smul, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_mul_of_nonneg_left hh hk

namespace Harmonic

private theorem sum_Ioc_succ (f : Word) {l r : ℕ} (hle : l ≤ r) :
    ∑ n ∈ Finset.Ioc l (r+1), f n = ∑ n ∈ Finset.Ioc l r, f n + f (r+1) := by
  have hs : Finset.Ioc l (r+1) = insert (r+1) (Finset.Ioc l r) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [hs, Finset.sum_insert (by simp), add_comm]

/-- A decreasing nonnegative weight costs only its initial value in a
uniform estimate for all prefix sums. -/
theorem summation_by_parts {f : Word} {l r : ℕ} {M : ℝ} {w : ℕ → ℝ}
    (hl : l ≤ r) (hw : ∀ n, l < n → 0 ≤ w n ∧ w (n+1) ≤ w n)
    (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, w n • f n‖ ≤ w (l+1) * M := by
  let S (j : ℕ) := ∑ n ∈ Finset.Ioc l j, f n
  let T (j : ℕ) := ∑ n ∈ Finset.Ioc l j, w n • f n
  have hd (j : ℕ) (hle : l ≤ j) (hje : j ≤ r) :
      ‖T j - w (j+1) • S j‖ ≤ (w (l+1) - w (j+1)) * M := by
    induction j, hle using Nat.le_induction with
    | base => simp [S,T]
    | succ j hle ih =>
      have h₁ : S (j+1) = S j + f (j+1) := sum_Ioc_succ f hle
      have h₂ : T (j+1) = T j + w (j+1) • f (j+1) :=
        sum_Ioc_succ (fun n => w n • f n) hle
      have h₄ := h (j+1) (by omega) hje
      have he : T (j+1) - w (j+1+1) • S (j+1) =
          (T j - w (j+1) • S j) + (w (j+1) - w (j+1+1)) • S (j+1) := by
        rw [h₁,h₂,sub_smul,smul_add,smul_add]
        abel
      rw [he]
      have hp := sub_nonneg.mpr (hw (j+1) (by omega)).2
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hp]
      have hi := ih (by omega)
      have hv : ‖S (j+1)‖ ≤ M := h₄
      linarith [mul_le_mul_of_nonneg_left hv hp]
  change ‖T r‖ ≤ _
  have hb : ‖S r‖ ≤ M := h r hl le_rfl
  have hp := (hw (r+1) (by omega)).1
  have ht := norm_add_le (T r - w (r+1) • S r) (w (r+1) • S r)
  rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hp] at ht
  linarith [hd r hl le_rfl, mul_le_mul_of_nonneg_left hb hp]

theorem harmonic_sum_le {f : Word} {l r : ℕ} {M : ℝ}
    (hl : l ≤ r) (h : ∀ j, l ≤ j → j ≤ r → ‖∑ n ∈ Finset.Ioc l j, f n‖ ≤ M) :
    ‖∑ n ∈ Finset.Ioc l r, f n / (n:ℂ)‖ ≤ (↑(l+1):ℝ)⁻¹ * M := by
  have hw (n : ℕ) (hn : l < n) : 0 ≤ (n:ℝ)⁻¹ ∧ (↑(n+1):ℝ)⁻¹ ≤ (n:ℝ)⁻¹ := by
    have hpos : 0 < n := by omega
    refine ⟨by positivity, ?_⟩
    have hle : (n:ℝ) ≤ (↑(n+1):ℝ) := by exact_mod_cast Nat.le_succ n
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : 0 < (n:ℝ)) hle
  simpa only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, div_eq_mul_inv,
    mul_comm] using summation_by_parts (w := fun n => (n:ℝ)⁻¹) hl hw h

end Harmonic
end Chowla.Levels
