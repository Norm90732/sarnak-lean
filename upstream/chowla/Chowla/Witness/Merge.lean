module

public import Chowla.Witness.Origin

/-! # One replacement with a uniform direction -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

variable {I : Type*}

/-- The only mixing property needed of a family of directions. -/
def Mixing (S : Finset I) (Q : I → Dir G) (ε : ℝ) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ F : G → ℝ, (∀ x, |F x| ≤ 1) →
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j), F (step b - step a)) ≤
      (𝔼 t, F t) + ε

theorem abs_box_le (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    |box A f| ≤ 1 := by
  unfold box
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le (draws_ne A) ?_)
  intro r _
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro x _
  exact (Complex.abs_re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

variable {S : Finset I} {Q : I → Dir G} {ε : ℝ}

/-- Replace the difference of two sampled directions at distinct labels
    by a uniform direction. On the diagonal the whole cost is at most one. -/
theorem Mixing.one (hm : Mixing S Q ε) (hε : 0 ≤ ε)
    {i j : I} (hi : i ∈ S) (hj : j ∈ S) (A : List (Dir G)) {f : G → ℂ}
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
      box A (multiplicativeDerivative f (step b - step a))) ≤
      box (full G :: A) f + (ε + if j = i then 1 else 0) := by
  by_cases he : j = i
  · rw [ite_eq_left he]
    have h0 := box_nonneg (A := full G :: A) (by simp) f
    refine le_trans (b := 1) ?_ (by linarith)
    apply Finset.expect_le (pairs_ne _)
    intro a _
    apply Finset.expect_le (pairs_ne _)
    intro b _
    exact box_le_one A (multiplicativeDerivative_norm_le_one f hf _)
  · rw [ite_eq_right he, add_zero, box_full]
    exact hm i hi j hj (Ne.symm he) (fun t => box A (multiplicativeDerivative f t))
      (fun t => abs_box_le A (multiplicativeDerivative_norm_le_one f hf t))

/-- One replacement, with the powers and diagonal cost explicit. -/
theorem Mixing.merge (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
  rw [pow_succ' (2 : ℕ)]
  refine (merge_difference S hS Q t hf).trans ?_
  have hdiag (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, (ε + if j = i then (1 : ℝ) else 0)) = ε + 1 / S.card := by
    rw [Finset.expect_add_distrib, Finset.expect_const hS]
    simp [Finset.expect_eq_sum_div_card, hi]
  have hstep (i : I) (hi : i ∈ S) :
      (𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a))) ≤
      (𝔼 j ∈ S, box (full G :: (List.replicate t (Q i) ++ List.replicate t (Q j))) f) +
      (ε + 1 / S.card) := by
    rw [← hdiag i hi, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun j hj => hm.one hε hi hj _ hf
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const hS]

theorem box_suffix (R A : List (Dir G)) (f : G → ℂ) :
    box (A ++ R) f = 𝔼 r ∈ draws R, box A (cubeProduct f (steps r)) := by
  rw [box_perm (List.perm_append_comm (l₁ := A) (l₂ := R)), box_append]

theorem box_splice (R A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ (B ++ (full G :: R))) f =
      𝔼 r ∈ draws R, box (full G :: (A ++ B)) (cubeProduct f (steps r)) := by
  rw [← List.append_assoc, box_perm List.perm_middle]
  rw [← List.cons_append, box_suffix R]

/-- Retain all additional directions and average them back after Jensen. -/
theorem Mixing.merge_suffix (hm : Mixing S Q ε) (hε : 0 ≤ ε) (hS : S.Nonempty)
    (t : ℕ) (R : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i) ++ R) f) ^ (2 ^ (t + t + 1)) ≤
      (𝔼 i ∈ S, 𝔼 j ∈ S,
        box (List.replicate t (Q i) ++ (List.replicate t (Q j) ++ (full G :: R))) f) +
      (ε + 1 / S.card) := by
  simp only [box_splice R, box_suffix R]
  rw [Finset.expect_comm S (draws R), ← avg_cycle (draws R) S S]
  refine (avg_pow _ (draws_ne R) _ _).trans ?_
  have hstep (r : List (G × G)) (_ : r ∈ draws R) :=
    hm.merge hε hS t (cubeProduct_norm_le_one f hf (steps r))
  refine (Finset.expect_le_expect hstep).trans_eq ?_
  rw [Finset.expect_add_distrib, Finset.expect_const (draws_ne R)]

end Chowla.Witness
