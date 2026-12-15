module

public import Chowla.Transport.UniformStep

/-! # Uniform costs for the bounded number of quotient steps -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {d H s D E : ℕ}

lemma coordCap_mono (d H : ℕ) (h : D ≤ E) : coordCap d H D ≤ coordCap d H E :=
  max_le_max (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ h)

lemma projectionCap_mono (d H : ℕ) (h : D ≤ E) :
    projectionCap d H D ≤ projectionCap d H E :=
  coordCap_mono _ _ h

lemma pieceCap_mono (d H : ℕ) (h : D ≤ E) : pieceCap d H D ≤ pieceCap d H E :=
  coordCap_mono _ _ (projectionCap_mono _ _ h)

lemma stepCost_mono (d : ℕ) (h : D ≤ E) : stepCost d D ≤ stepCost d E := by
  have h' : width D D ≤ width E E := by
    apply Nat.ceil_mono
    exact add_le_add (mul_self_le_mul_self (Nat.cast_nonneg _) (Nat.cast_le.mpr h)) le_rfl
  exact Nat.mul_le_mul h (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h') 1) d)

def affineCost (s D : ℕ) := (s+1)*2^s*D*4^s

lemma affineCost_ge (s D : ℕ) : D ≤ affineCost s D :=
  (Nat.le_mul_of_pos_left D (show 0 < (s+1)*2^s by positivity)).trans
    (Nat.le_mul_of_pos_right _ (by positivity))

def advance (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (pieceCap d H D)))

def localCost (s d H : ℕ) (mul : ℕ → ℕ) (D n : ℕ) :=
  (advance s d H mul)^[length s - n] D

def commonCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  projectionCap d H (localCost s d H mul D 0)

def combine (d H M : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max (coordCap d H M) D)

def globalCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (combine d H (commonCost s d H mul D) mul)^[length s] 1

def residualCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  mul (max D (affineCost s (globalCost s d H mul D)))

def testCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  let M := commonCost s d H mul D
  d * M * nodes (stepCost d M) (length s)

def listCost (s d H : ℕ) (mul : ℕ → ℕ) (D : ℕ) :=
  (stepCost d (commonCost s d H mul D))^(length s)

variable {mul : ℕ → ℕ}

lemma localCost_mono (hm : ∀ X, X ≤ mul X) (n : ℕ) :
    localCost s d H mul D n ≤ localCost s d H mul D 0 := by
  have h : Monotone (fun i => (advance s d H mul)^[i] D) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [Function.iterate_succ_apply']
    exact (le_max_left _ _).trans (hm _)
  exact h (Nat.sub_le_sub_left (Nat.zero_le n) _)

lemma localCost_succ (mul : ℕ → ℕ) {n : ℕ} (hn : n < length s) :
    localCost s d H mul D n =
      advance s d H mul (localCost s d H mul D (n+1)) := by
  unfold localCost
  nth_rw 1 [show length s - n = (length s - (n+1)) + 1 by omega]
  rw [Function.iterate_succ_apply']

lemma remaining_lt {t k : ℕ} (ht : 1 ≤ t) (hk : k ≤ s) :
    remaining s t k < length s ∨ s = 0 := by
  by_cases hs : s = 0
  · exact Or.inr hs
  have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  left
  unfold remaining length
  omega

end Chowla.Transport
