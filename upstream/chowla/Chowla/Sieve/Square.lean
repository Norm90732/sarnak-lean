module

public import Chowla.Sieve.Limit
public import Chowla.LinearForms.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Squaring before prime majorization

In the square, the two starting points differ by a new parameter d.
At fixed d both occurrences of a slope combine into a single bounded
function. Thus a k-term sample needs only the k-th Gowers norm of
the unbounded sieve discrepancy. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve

section Ring
variable {K : Type*} [CommRing K] [Fintype K] {k : ℕ}

def progression (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) : ℂ :=
  𝔼 v, ∏ i, F i (v + h i * p)

lemma progression_bound_one (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (p : K) :
    ‖progression h F p‖ ≤ 1 := by
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro v _
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hF i _

private lemma sq_complex (a : ℂ) : ((‖a‖^2 : ℝ) : ℂ) = a * star a := by
  change _ = a * starRingEnd ℂ a
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem progression_square (h : Fin k → K) (F : Fin k → K → ℂ) (p : K) :
    ((‖progression h F p‖^2 : ℝ) : ℂ) =
    𝔼 d, progression h (fun i => multiplicativeDerivative (F i) d) p := by
  let v (x : K) := ∏ i, F i (x + h i * p)
  rw [sq_complex]
  change (𝔼 x, v x) * star (𝔼 x, v x) = _
  rw [← gowersMoment_one]
  change (𝔼 d, 𝔼 x, v x * star (v (x+d))) = _
  refine expect_congr rfl fun d _ => expect_congr rfl fun x _ => ?_
  change v x * (starRingEnd ℂ) (v (x+d)) = _
  unfold v
  rw [map_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [multiplicativeDerivative, starRingEnd_apply, add_right_comm x d]

theorem progression_square_test (hk : 0 < k) (h : Fin k → K) (F : Fin k → K → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (b : K → ℂ) :
    ‖𝔼 p, b p * ((‖progression h F p‖^2 : ℝ) : ℂ)‖ ≤ gowersNorm k b := by
  simp only [progression_square, mul_expect]
  rw [expect_comm]
  refine (RCLike.norm_expect_le (K := ℂ)).trans (expect_le univ_nonempty ?_)
  intro d _
  simp only [progression, mul_expect]
  apply progression_bound hk
  intro i x
  rw [multiplicativeDerivative, norm_mul, norm_star]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hF i x)).trans (hF i _)

end Ring

section Field
variable {K : Type*} [Field K] [Fintype K] {k : ℕ}

theorem unweighted_square (h : Fin (k+1) → K) (F : Fin (k+1) → K → ℂ)
    (hne : ∀ i : Fin k, h 0 ≠ h i.succ) (hF : ∀ i x, ‖F i x‖ ≤ 1) :
    (𝔼 p, ‖progression h F p‖^2) ≤ gowersNorm (k+1) (F 0) := by
  have hb := progression_weighted_bound (h 0) (fun i : Fin k => h i.succ)
    hne (F 0) (fun p => star (progression h F p)) (fun i => F i.succ)
    (fun x => by rw [norm_star]; exact progression_bound_one h F hF x)
    (fun i => hF i.succ)
  have he (p : K) : (𝔼 v, star (progression h F p) *
      (F 0 (v + h 0 * p) * ∏ i : Fin k, F i.succ (v + h i.succ * p))) =
      ((‖progression h F p‖^2 : ℝ) : ℂ) := by
    rw [← mul_expect, sq_complex, mul_comm]
    congr 1
    unfold progression
    exact expect_congr rfl fun v _ => (Fin.prod_univ_succ (fun i => F i (v + h i * p))).symm
  simp only [he, ← complex_ofReal_expect, Complex.norm_real, Real.norm_eq_abs] at hb
  exact (le_abs_self _).trans hb

end Field

variable {s R P N : ℕ} [Fact N.Prime]

lemma weight_square (hs : 0 < s) (h : Fin s → ZMod N) (F : Fin s → ZMod N → ℂ)
    (hF : ∀ i x, ‖F i x‖ ≤ 1) (s₀ P R : ℕ) :
    (𝔼 p, weight s₀ R P p.val * ‖progression h F p‖^2) ≤
      (𝔼 p, ‖progression h F p‖^2) + gowersNorm s (fluctuation s₀ R P 0 N (N := N)) := by
  have hb := progression_square_test hs h F hF (fluctuation s₀ R P 0 N)
  have he (p : ZMod N) :
      fluctuation s₀ R P 0 N p * ((‖progression h F p‖^2 : ℝ) : ℂ) =
      ((weight s₀ R P p.val * ‖progression h F p‖^2 - ‖progression h F p‖^2 : ℝ) : ℂ) := by
    have hp : p.val ∈ Ico 0 N := mem_Ico.mpr ⟨Nat.zero_le _, p.val_lt⟩
    rw [fluctuation, ite_eq_left hp]
    push_cast
    ring
  simp only [he, ← complex_ofReal_expect, expect_sub_distrib, Complex.norm_real,
    Real.norm_eq_abs] at hb
  linarith [(le_abs_self _).trans hb]

end Chowla.Sieve
