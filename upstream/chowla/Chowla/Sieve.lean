module

public import Chowla.Sieve.Gowers
public import Chowla.Sieve.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # An elementary prime majorant uniform in Gowers norms

For s,R > 0 take P ≥ 2^(R (26(R+1)2^s + 1)). The nonnegative
weight dominates log P at every prime above P after a polynomial
loss in R. Its centered restriction to any interval of canonical
representatives has s-th Gowers moment at most C(s) 2^(-R)
on every cyclic group of order N ≥ P.

All constants and thresholds are explicit. In applications one
squares a progression average before applying the majorant.
-/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

def uniformityConstant (s : ℕ) : ℝ :=
  (2 : ℝ)^(2^s : ℕ) *
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s))

def fluctuation (s R P lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then (weight s R P z.val : ℂ) - 1 else 0

variable {s R P N t : ℕ}

lemma fluctuation_eq (s R P lo hi : ℕ) {N : ℕ} :
    fluctuation s R P lo hi (N := N) =
    centered Subtype.val (bands R (height s R P)) (depth R (height s R P)) lo hi := by
  funext z
  simp [fluctuation, centered, weight, sieve]

lemma cubeError_le (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) (ht : t ≤ 2^s) :
    cubeError Subtype.val (bands R (height s R P)) (depth R (height s R P)) N s t ≤
    (6 * (2 : ℝ)^s * (s+1) + modelConstant (2^s)) * (2⁻¹ : ℝ)^R := by
  have hN' : 0 < N := lt_of_lt_of_le ((Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le
    hP) hN
  unfold cubeError
  rw [add_mul]
  refine add_le_add ?_ (model_bound hR ht _)
  refine (mul_le_mul_of_nonneg_left (cost_at_scale hR hP hN ht) (by positivity)).trans ?_
  field_simp
  exact le_rfl

variable [NeZero N]

/-- Gowers uniformity with all parameters displayed. -/
theorem uniformity (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R := by
  rw [fluctuation_eq, uniformityConstant, mul_assoc]
  exact gowers_bound (fun p => (index_prime p).two_le) index_coprime _ _
    (bands_disjoint R (height s R P)) lo hi hs (fun _ ht => cubeError_le hR hP hN ht)

/-- A convenient threshold form without taking real roots. -/
theorem uniformity_le (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (lo hi : ℕ) {ε : ℝ} (hε : 0 ≤ ε)
    (herr : uniformityConstant s ≤ (2 : ℝ)^R * ε^(2^s : ℕ)) :
    gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  refine le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε
    ((uniformity hs hR hP hN lo hi).trans ?_)
  rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm]
  exact herr

/-- The full comparison certificate. The degree and constants are independent
of P, the ambient finite group, and the interval endpoints. -/
theorem prime_majorant (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N) :
    (∀ n, 0 ≤ weight s R P n) ∧
    (∀ n, n.Prime → P ≤ n → Real.log P ≤ loss s R * weight s R P n) ∧
    (∀ lo hi, gowersNorm s (fluctuation s R P lo hi (N := N)) ^ (2^s) ≤
      uniformityConstant s * (2⁻¹ : ℝ)^R) :=
  ⟨weight_nonneg s R P, fun _ hp hn => prime_le_weight hR hP hp hn,
    uniformity hs hR hP hN⟩

end Chowla.Sieve
