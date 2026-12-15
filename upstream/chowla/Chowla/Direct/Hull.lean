module

public import Chowla.Extract.Energy
public import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Closed mixtures of interval detectors

The bound on the pairing supplied by a direct estimate is affine in
the Gowers power. Its sublevel set in the test variable is closed and
convex in the topology of pointwise convergence.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open Chowla.Extract Chowla.Reverse
open scoped BigOperators

namespace Chowla.Direct

variable {s M : ℕ} {δ τ : ℝ} {F U : ℤ → ℂ} {S : Set (ℤ → ℂ)}

theorem continuous_correlation (Q : Finset ℤ) (F : ℤ → ℂ) :
    Continuous (finiteCorrelation Q F) := by
  unfold finiteCorrelation
  simp only [Finset.expect_eq_sum_div_card]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul (continuous_apply x).star

theorem correlation_linear_right (Q : Finset ℤ) (F U V : ℤ → ℂ) (a b : ℝ) :
    finiteCorrelation Q F (a • U + b • V) =
      a • finiteCorrelation Q F U + b • finiteCorrelation Q F V := by
  simp only [finiteCorrelation, Pi.add_apply, Pi.smul_apply, Complex.real_smul, Complex.star_def,
    map_add, map_mul, Complex.conj_ofReal, Finset.mul_expect, ← Finset.expect_add_distrib]
  apply Finset.expect_congr rfl
  intro _ _
  ring

/-- The same affine inequality passes to an arbitrary closed mixture. -/
theorem detects_hull (hτ : 0 ≤ τ)
    (hS : ∀ V ∈ S, Detects s M δ τ F V) (hU : U ∈ closedConvexHull ℝ S) :
    Detects s M δ τ F U := by
  let α := τ ^ (2 ^ s)
  let R := α * δ + finiteSupportGowersNorm s (window M) F ^ (2 ^ s)
  let C := {W : ℤ → ℂ | α * ‖finiteCorrelation (window M) F W‖ ≤ R}
  have hc : IsClosed C :=
    isClosed_le (continuous_const.mul (continuous_correlation (window M) F).norm) continuous_const
  have hv : Convex ℝ C := by
    intro V hV W hW a b ha hb hab
    change α * ‖finiteCorrelation (window M) F V‖ ≤ R at hV
    change α * ‖finiteCorrelation (window M) F W‖ ≤ R at hW
    change α * ‖finiteCorrelation (window M) F (a • V + b • W)‖ ≤ R
    rw [correlation_linear_right]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hτ _)).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hV ha, mul_le_mul_of_nonneg_left hW hb,
      congrArg (fun t : ℝ => t * R) hab]
  exact closedConvexHull_min (show S ⊆ C from fun V hV => hS V hV) hv hc hU

/-- Only equality on the tested window is needed. This accommodates a
short final progression, padded by a zero-extended first input. -/
theorem detects_of_direct_hull (hs : 0 < s) (hM : 0 < M) (hδ : 0 ≤ δ) (hτ : 0 ≤ τ)
    (hF : ∀ x ∈ window M, ‖F x‖ ≤ 1)
    (hS : ∀ V ∈ S, ∀ x ∈ window M, ‖V x‖ ≤ 1)
    (hd : ∀ V ∈ S, δ ≤ ‖finiteCorrelation (window M) F V‖ →
      τ ≤ finiteSupportGowersNorm s (window M) F)
    (hU : ∃ V ∈ closedConvexHull ℝ S, ∀ x ∈ window M, F x ≠ 0 → V x = U x) :
    Detects s M δ τ F U := by
  obtain ⟨V,hV,he⟩ := hU
  have heq : finiteCorrelation (window M) F V = finiteCorrelation (window M) F U := by
    apply Finset.expect_congr rfl
    intro x hx
    by_cases h : F x = 0
    · simp [h]
    · rw [he x hx h]
  have hh := detects_hull hτ
    (fun W hW => detects_of_direct hs hM hδ hτ hF (hS W hW) (hd W hW)) hV
  unfold Detects at hh ⊢
  rwa [← heq]

end Chowla.Direct
