module

public import Chowla.Sieve.BandCost
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Choosing the sieve scale

Use the largest endpoint z obtained by repeated squaring from 2^R
with z to the power 26(R+1)2^s + 1 at most P. The exponent exceeds
the expense of the mixed divisor expansion by one. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def level (s R : ℕ) : ℕ := 26 * (R+1) * 2^s + 1

def threshold (s R : ℕ) : ℕ := 2 ^ (R * level s R)

/-- Number of candidate bands used at scale P. -/
def height (s R P : ℕ) : ℕ := Nat.log 2 (Nat.log (threshold s R) P)

/-- The weight used at order s and truncation parameter R. -/
def weight (s R P : ℕ) : ℕ → ℝ := sieve R (height s R P)

/-- Loss in comparing the logarithmic prime weight to the nonnegative weight. -/
def loss (s R : ℕ) : ℝ := 2 * level s R * (Real.exp 10 * (R : ℝ)^8)

variable {s R P N t : ℕ}

lemma level_gt (s R : ℕ) : 1 < level s R := by
  unfold level
  have : 0 < 26 * (R+1) * 2^s := by positivity
  omega

lemma threshold_gt (s : ℕ) (hR : 0 < R) : 1 < threshold s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  exact one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma edge_gt (hR : 0 < R) (k : ℕ) : 1 < edge R k :=
  one_lt_pow₀ (by decide : (1:ℕ) < 2) (by positivity)

lemma threshold_pow (s R k : ℕ) :
    threshold s R ^ (2^k) = edge R k ^ level s R := by
  rw [threshold, edge, ← pow_mul, ← pow_mul]
  congr 1
  ring

lemma in_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) ^ level s R ≤ P ∧ P < edge R (height s R P) ^ (2 * level s R) := by
  let a := threshold s R
  let n := Nat.log a P
  let k := Nat.log 2 n
  have ha : 1 < a := threshold_gt s hR
  have hn : 0 < n := Nat.log_pos ha hP
  have hP' : 0 < P := (Nat.zero_lt_one.trans ha).trans_le hP
  constructor
  · rw [← threshold_pow]
    exact (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
      (Nat.pow_log_le_self 2 hn.ne')).trans (Nat.pow_log_le_self a hP'.ne')
  · have h : P < a ^ (2 ^ (k+1)) :=
      (Nat.lt_pow_succ_log_self ha P).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_one.trans ha)
        (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) n))
    have he : a ^ (2 ^ (k+1)) = edge R k ^ (2 * level s R) := by
      rw [pow_succ, pow_mul, show a = threshold s R from rfl, threshold_pow, ← pow_mul,
        mul_comm (level s R) 2]
    rw [he] at h
    exact h

lemma edge_lt_scale (hR : 0 < R) (hP : threshold s R ≤ P) :
    edge R (height s R P) < P := by
  have h := pow_lt_pow_right₀ (edge_gt hR (height s R P)) (level_gt s R)
  rw [pow_one] at h
  exact h.trans_le (in_scale hR hP).1

lemma weight_nonneg (s R P n : ℕ) : 0 ≤ weight s R P n := sieve_nonneg _ _ _

lemma loss_pos (s : ℕ) (hR : 0 < R) : 0 < loss s R := by
  have : 0 < level s R := Nat.zero_lt_one.trans (level_gt s R)
  unfold loss
  positivity

/-- Domination at every prime above P. -/
theorem prime_le_weight (hR : 0 < R) (hP : threshold s R ≤ P) {n : ℕ}
    (hp : n.Prime) (hn : P ≤ n) :
    Real.log P ≤ loss s R * weight s R P n := by
  have he := edge_lt_scale hR hP
  have htop := (in_scale hR hP).2
  have hP0 : 0 < P := (edge_pos _ _).trans he
  have hp' := sieve_prime hR hp (he.trans_le hn)
  calc
    _ ≤ Real.log (((edge R (height s R P) ^ (2*level s R) : ℕ) : ℝ)) :=
      Real.log_le_log (Nat.cast_pos.mpr hP0) (by exact_mod_cast htop.le)
    _ = 2 * level s R * Real.log (edge R (height s R P)) := by
      rw [Nat.cast_pow, Real.log_pow]
      push_cast
      rfl
    _ ≤ 2 * level s R * (sieve R (height s R P) n * (Real.exp 10 * (R : ℝ)^8)) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = _ := by unfold weight loss; ring

theorem cost_at_scale (hR : 0 < R) (hP : threshold s R ≤ P) (hN : P ≤ N)
    (ht : t ≤ 2^s) :
    expansionCost Subtype.val (bands R (height s R P)) (depth R (height s R P)) t
      ≤ (N : ℝ) * (2⁻¹ : ℝ)^R := by
  let k := height s R P
  let e := 26 * (R+1) * 2^s
  refine (expansion_bound hR ht k).trans ?_
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have he : edge R k ^ e * 2^R ≤ N := by
    have hz : 2^R ≤ edge R k := by simpa using edge_mono R (Nat.zero_le k)
    refine (Nat.mul_le_mul_left (edge R k ^ e) hz).trans ?_
    rw [← pow_succ]
    exact (in_scale hR hP).1.trans hN
  exact_mod_cast he

end Chowla.Sieve
