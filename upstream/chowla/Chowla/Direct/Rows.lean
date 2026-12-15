module

public import Chowla.Direct.Hull
public import Chowla.Extract.Swap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a mean of local words to the Gowers powers on rows -/

@[expose] public section
set_option autoImplicit false

open Finset OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s N M P j : ℕ} {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ} {T : Finset ℕ}

theorem window_expect (K : ℕ) (F : ℤ → ℂ) :
    (𝔼 x ∈ window K, F x) = 𝔼 y ∈ range K, F (y : ℤ) := by
  have he : window K = (range K).image (fun y : ℕ => (y : ℤ)) := by
    ext x
    rw [mem_Ico, mem_image]
    constructor
    · intro h
      exact ⟨x.toNat, mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
    · rintro ⟨y, hy, rfl⟩
      have := mem_range.mp hy
      omega
  rw [he, expect_image (show Set.InjOn (fun y : ℕ => (y : ℤ)) (range K) from
    fun _ _ _ _ h => Int.ofNat_injective h)]

/-- Exact normalization of the padded row expansion. -/
theorem split_correlation (hB : Supported N B) (hj : 0 < j) (hcover : N ≤ j * M)
    (U : ℤ → ℂ) :
    finiteCorrelation (window N) B U =
      ((j : ℂ) * M / N) * (𝔼 b ∈ range j, finiteCorrelation (window M)
        (fun y => B ((b : ℤ) + j * y)) (fun y => U ((b : ℤ) + j * y))) := by
  let F (x : ℕ) := B x * star (U x)
  have hF (x : ℕ) (hx : N ≤ x) : F x = 0 := by
    have hn : (x : ℤ) ∉ window N := fun h => by
      have := (mem_Ico.mp h).2
      omega
    rw [show F x = B x * star (U x) from rfl, hB x hn, zero_mul]
  rw [finiteCorrelation, window_expect, split_starts hj hcover F hF]
  refine congrArg (_ * ·) (expect_congr rfl fun b _ => ?_)
  rw [finiteCorrelation, window_expect]
  simp only [F, Nat.cast_add, Nat.cast_mul]

/-- A detector on each row yields a large mean of the row powers.
The padded length M need only cover every row and overcount the full
interval by a factor of at most two. -/
theorem rows_of_detects (hB : Supported N B) (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N)
    (hτ : 0 ≤ τ)
    (hd : ∀ j ∈ T, ∀ b ∈ range j, Detects s M δ τ
      (fun y => B ((b : ℤ) + j * y)) (fun y => C j ((b : ℤ) + j * y)))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  let α := τ ^ (2 ^ s)
  have hα : 0 ≤ α := pow_nonneg hτ _
  have hu (j) (h : j ∈ T) :
      α * ‖finiteCorrelation (window N) B (C j)‖ ≤
      2 * (α * δ + 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)) := by
    obtain ⟨hpos, hlo, hhi⟩ := hj j h
    have hfac : ‖(j : ℂ) * M / N‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast,
        div_le_iff₀ (Nat.cast_pos.mpr hN)]
      exact_mod_cast hhi
    rw [split_correlation hB hpos hlo, norm_mul, mul_left_comm]
    apply mul_le_mul hfac _ (by positivity) (by norm_num)
    apply (mul_le_mul_of_nonneg_left (RCLike.norm_expect_le (K := ℂ)) hα).trans
    have hdj := hd j h
    unfold Detects at hdj
    have hr := expect_le_expect hdj
    rw [← mul_expect, expect_add_distrib, expect_const
      (show (range j).Nonempty from ⟨0, mem_range.mpr hpos⟩)] at hr
    exact hr
  rw [mean_corr] at hc
  have hmean := mul_le_mul_of_nonneg_left (hc.trans (RCLike.norm_expect_le (K := ℂ))) hα
  rw [mul_expect] at hmean
  have hh := hmean.trans (expect_le_expect hu)
  rw [← mul_expect, expect_add_distrib, expect_const hT] at hh
  change α * δ ≤ 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b ^ (2 ^ s)
  linarith only [hh]


/-- Transfer from closed mixtures of local words. A witness may be
chosen separately on each progression and only needs to agree where
the row of B is nonzero. -/
theorem rows_of_direct_hull {S : Set (ℤ → ℂ)}
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, ∀ F : ℤ → ℂ, (∀ x ∈ window M, ‖F x‖ ≤ 1) →
      δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hC : ∀ j ∈ T, ∀ b ∈ range j, ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M,
      B ((b : ℤ) + j * x) ≠ 0 → V x = C j ((b : ℤ) + j * x))
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ ?_ hc
  intro j h b hb
  exact detects_of_direct_hull hs hM hδ hτ (fun _ _ => hBu _) hS
    (fun V hV => hd V hV _ (fun _ _ => hBu _)) (hC j h b hb)

end Chowla.Direct
