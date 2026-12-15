module

public import Chowla.Sieve.Square
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Arbitrary bounded prime weights in samples of linear forms -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

private lemma square_mean {ι : Type*} (T : Finset ι) (a b : ι → ℂ)
    (ha : ∀ n ∈ T, ‖a n‖ ≤ 1) :
    ‖𝔼 n ∈ T, a n * b n‖ ^ 2 ≤ 𝔼 n ∈ T, ‖b n‖^2 := by
  by_cases hT : T.Nonempty
  · have h : ‖𝔼 n ∈ T, a n * b n‖ ≤ 𝔼 n ∈ T, ‖b n‖ := by
      refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le_expect ?_)
      intro n hn
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (ha n hn)
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
    simpa only [mul_one, one_pow, expect_const hT] using
      expect_mul_sq_le_sq_mul_sq T (fun n => ‖b n‖) (fun _ => (1:ℝ))
  · simp [not_nonempty_iff_eq_empty.mp hT]

variable {N s R P k : ℕ}

/-- Remove the external prime weight once, before the two Cauchy--Schwarz
estimates for the progression. Arbitrary subsets of primes are allowed. -/
theorem sample_majorized [NeZero N] (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1) (b : ZMod N → ℂ) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * b n‖^2 ≤
      loss s R * 𝔼 x : ZMod N, weight s R P x.val * ‖b x‖^2 := by
  let φ (n : ℕ) : ZMod N := n
  let W (z : ZMod N) := weight s R P z.val * ‖b z‖^2
  have hφ (n : ℕ) (hn : n ∈ S) : (φ n).val = n := ZMod.val_natCast_of_lt (hS n hn).2.2
  have hin : Set.InjOn φ S := by
    intro i hi j hj he
    exact (hφ i hi).symm.trans ((congrArg ZMod.val he).trans (hφ j hj))
  have hw (x : ZMod N) : 0 ≤ W x := mul_nonneg (weight_nonneg _ _ _ _) (sq_nonneg _)
  have hl := (loss_pos s hR).le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by
    exact_mod_cast ((threshold_gt s hR).le.trans hP))
  have hsum : Real.log P * (∑ n ∈ S, ‖b (φ n)‖^2) ≤ loss s R * ∑ x, W x := by
    calc
      _ ≤ loss s R * ∑ x ∈ S.image φ, W x := by
        rw [sum_image hin, mul_sum, mul_sum]
        refine sum_le_sum fun n hn => ?_
        obtain ⟨h₁, h₂, _⟩ := hS n hn
        change _ ≤ loss s R * (weight s R P (φ n).val * ‖b (φ n)‖^2)
        rw [hφ n hn, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (prime_le_weight hR hP h₁ h₂) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hw x) hl
  calc
    _ ≤ Real.log P * (S.card / (N : ℝ)) * (𝔼 n ∈ S, ‖b (φ n)‖^2) :=
      mul_le_mul_of_nonneg_left (square_mean S a (fun n => b (φ n)) ha) (by positivity)
    _ = (Real.log P * ∑ n ∈ S, ‖b (φ n)‖^2) / N := by
      rw [← card_mul_expect]
      ring
    _ ≤ (loss s R * ∑ x, W x) / N := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = _ := by rw [Fintype.expect_eq_sum_div_card, ZMod.card, mul_div_assoc]

variable [Fact N.Prime]

/-- The field endpoint. The characteristic N may be any prime large
enough for the tested integers. The other slopes need only differ
from the first. -/
theorem prime_progression (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n.Prime ∧ P ≤ n ∧ n < N)
    (a : ℕ → ℂ) (ha : ∀ n ∈ S, ‖a n‖ ≤ 1)
    (h : Fin (k+1) → ZMod N) (F : Fin (k+1) → ZMod N → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) * ‖𝔼 n ∈ S, a n * progression h F n‖^2 ≤
      loss s R * (gowersNorm s (F 0) +
        gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  refine (sample_majorized hR hP S hS a ha (progression h F)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((weight_square (Nat.succ_pos k) h F hF s P R).trans
      (add_le_add ((unweighted_square h F hne hF).trans
        (gowersNorm_mono (Nat.succ_pos k) hks _))
        (gowersNorm_mono (Nat.succ_pos k) hks _))) (loss_pos _ hR).le

end Chowla.Sieve
