module

public import Chowla.Witness.Merge

/-! # Iteration of the coprime-direction replacement -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

section Powers

/-- Powers on the unit interval amplify an additive comparison error
    by at most the exponent. -/
theorem pow_le_error {x y δ : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hδ : 0 ≤ δ) (h : x ≤ y + δ) (n : ℕ) :
    x ^ n ≤ y ^ n + n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ]
    calc
      _ ≤ (y ^ n + n * δ) * x := mul_le_mul_of_nonneg_right ih hx
      _ = y ^ n * x + n * δ * x := add_mul _ _ _
      _ ≤ y ^ n * (y + δ) + n * δ :=
        add_le_add (mul_le_mul_of_nonneg_left h (pow_nonneg hy _))
          (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) hδ) hx')
      _ ≤ _ := by
        have hh := mul_le_of_le_one_left hδ (show y ^ n ≤ 1 from pow_le_one₀ hy hy')
        linarith only [hh]

/-- Number of squarings needed to replace one block of t steps. -/
def depth : ℕ → ℕ
  | 0 => 0
  | t + 1 => t + t + 1 + depth t + depth t

def cost : ℕ → ℝ
  | 0 => 0
  | t + 1 => cost t + (2 : ℝ) ^ depth t * (cost t + 2 ^ depth t)

theorem cost_nonneg (t : ℕ) : 0 ≤ cost t := by
  induction t with
  | zero => simp [cost]
  | succ t ih =>
    rw [cost]
    positivity

theorem three_powers (t : ℕ) {x y z w δ : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hδ : 0 ≤ δ) (h₁ : x ^ (2 ^ (t + t + 1)) ≤ y + δ)
    (h₂ : y ^ (2 ^ depth t) ≤ z + cost t * δ)
    (h₃ : z ^ (2 ^ depth t) ≤ w + cost t * δ) :
    x ^ (2 ^ depth (t + 1)) ≤ w + cost (t + 1) * δ := by
  have he := pow_le_error (pow_nonneg hx _) (pow_le_one₀ hx hx') hy hy' hδ h₁ (2 ^ depth t)
  have h₄ : (x ^ (2 ^ (t + t + 1))) ^ (2 ^ depth t) ≤
      z + (cost t + 2 ^ depth t) * δ := by
    push_cast at he
    linarith only [he, h₂]
  have hh := cost_nonneg t
  have h₅ := pow_le_error (pow_nonneg (pow_nonneg hx _) _)
    (pow_le_one₀ (pow_nonneg hx _) (pow_le_one₀ hx hx'))
    hz hz' (by positivity) h₄ (2 ^ depth t)
  push_cast at h₅
  rw [depth, pow_add (2 : ℕ) (_ + _) (depth t), pow_add (2 : ℕ) _ (depth t),
    pow_mul, pow_mul, cost]
  linarith only [h₅, h₃]

end Powers

/-- A block of uniform directions, of the final order for t steps. -/
def block (G : Type*) [Fintype G] [Nonempty G] (t : ℕ) : List (Dir G) :=
  List.replicate (2 ^ t - 1) (full G)

theorem block_succ (t : ℕ) (R : List (Dir G)) :
    block G (t + 1) ++ R = block G t ++ (block G t ++ (full G :: R)) := by
  have h : 2 ^ (t + 1) - 1 = (2 ^ t - 1) + ((2 ^ t - 1) + 1) := by
    have hp : 0 < (2 : ℕ) ^ t := pow_pos (by decide) _
    rw [pow_succ]
    omega
  unfold block
  rw [h, List.replicate_add, List.replicate_add]
  simp only [List.replicate_one, List.append_assoc, List.cons_append, List.nil_append]

variable {I : Type*} {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replacing a family of t repeated directions by 2^t − 1 independent
    uniform directions. R records all external directions held in reserve. -/
theorem Mixing.iterate (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i) ++ R) f) ^ (2 ^ depth t) ≤
      box (block G t ++ R) f + cost t * (ε + 1 / S.card) := by
  induction t generalizing R with
  | zero => simp [block, depth, cost, Finset.expect_const hS]
  | succ t ih =>
    let A := fun i => List.replicate t (Q i)
    let U := block G t
    let T := full G :: R
    let δ := ε + 1 / S.card
    let Y := 𝔼 i ∈ S, 𝔼 j ∈ S, box (A i ++ (A j ++ T)) f
    let Z := 𝔼 j ∈ S, box (A j ++ (U ++ T)) f
    have hsecond : Y ^ (2 ^ depth t) ≤ Z + cost t * δ := by
      unfold Y Z
      rw [Finset.expect_comm]
      refine (avg_pow S hS (depth t) _).trans ?_
      have hpt (j : I) (_ : j ∈ S) :
          (𝔼 i ∈ S, box (A i ++ (A j ++ T)) f) ^ (2 ^ depth t) ≤
          box (A j ++ (U ++ T)) f + cost t * δ := by
        rw [box_perm (List.perm_append_comm_assoc (A j) U T)]
        exact ih (A j ++ T)
      refine (Finset.expect_le_expect hpt).trans_eq ?_
      rw [Finset.expect_add_distrib, Finset.expect_const hS]
    rw [block_succ]
    refine three_powers t ?_ ?_ ?_ ?_ ?_ ?_ ?_ (hm.merge_suffix hε hS t R hf)
      hsecond (ih (U ++ T))
    · apply Finset.expect_nonneg
      intro i _
      exact box_nonneg (by simp [List.replicate_succ]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro i _
      apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp) f
    · exact Finset.expect_le hS fun _ _ => Finset.expect_le hS fun _ _ => box_le_one _ hf
    · apply Finset.expect_nonneg
      intro j _
      exact box_nonneg (by simp [T]) f
    · exact Finset.expect_le hS fun _ _ => box_le_one _ hf
    · exact add_nonneg hε (by positivity)

/-- The final uniform box is exactly the ambient Gowers power. -/
theorem Mixing.concat (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    {t : ℕ} (ht : 0 < t) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate t (Q i)) f) ^ (2 ^ depth t) ≤
      gowersNorm (2 ^ t - 1) f ^ (2 ^ (2 ^ t - 1)) + cost t * (ε + 1 / S.card) := by
  have hpow : 1 < (2 : ℕ) ^ t := one_lt_pow₀ (by decide) ht.ne'
  have he := hm.iterate hε hS t [] hf
  simpa only [List.append_nil, block, box_uniform_pow _ (Nat.sub_pos_of_lt hpow)] using he

end Chowla.Witness
