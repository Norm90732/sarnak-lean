module

public import Chowla.Witness.Mixed

/-! # Duplicating the label and removing the common origin -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A punctured face after the first step has been fixed. -/
def leaf (A : List (Dir G)) (f : G → ℂ) (h x : G) : ℂ :=
  𝔼 r ∈ draws A, star (f (x + h)) * puncture (multiplicativeDerivative f h) (steps r) x

theorem box_origin (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f =
      (𝔼 x, f x * (𝔼 a ∈ pairs Q, leaf A f (step a) x)).re := by
  rw [box_cons]
  simp only [leaf, Finset.mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs Q) (draws A)]
  apply Finset.expect_congr rfl
  intro a _
  unfold box
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro x _
  rw [cube_puncture, multiplicativeDerivative, mul_assoc]

/-- The two families after the original common vertex is removed. -/
def corner (A B : List (Dir G)) (f : G → ℂ) (h k : G) : ℝ :=
  mixed A B (fun x => star (f (x + h)) * f (x + k))
    (multiplicativeDerivative f h) (fun x => star (multiplicativeDerivative f k x))

theorem leaf_cross (A B : List (Dir G)) (f : G → ℂ) (h k : G) :
    (𝔼 x, (leaf A f h x * star (leaf B f k x)).re) = corner A B f h k := by
  simp only [leaf, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (draws A) (draws B)]
  unfold corner mixed
  apply Finset.expect_congr rfl
  intro r _
  apply Finset.expect_congr rfl
  intro s _
  apply Finset.expect_congr rfl
  intro x _
  simp only [puncture_star, star_mul, star_star]
  congr 1
  ring

theorem corner_bound (A B : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (h k : G) :
    corner A B f h k ^ (2 ^ (A.length + B.length)) ≤
      box (A ++ B) (multiplicativeDerivative f (k - h)) := by
  rw [← box_cross]
  exact mixed_bound A B _ _ _ (multiplicativeDerivative_norm_le_one f hf h)
    (fun x => by rw [norm_star]; exact multiplicativeDerivative_norm_le_one f hf k x)

variable {I : Type*}

/-- Cauchy–Schwarz at the original common vertex. The label and all
    its sampled directions are independently duplicated. -/
theorem drop_origin (S : Finset I) (Q : I → Dir G) (A : I → List (Dir G))
    {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (Q i :: A i) f) ^ 2 ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        corner (A i) (A j) f (step a) (step b) := by
  let V := fun (i : I) (x : G) => 𝔼 a ∈ pairs (Q i), leaf (A i) f (step a) x
  have he : (𝔼 i ∈ S, box (Q i :: A i) f) =
      (𝔼 x, f x * (𝔼 i ∈ S, V i x)).re := by
    rw [re_avg]
    simp_rw [Finset.mul_expect S, re_avg S]
    rw [Finset.expect_comm Finset.univ S]
    apply Finset.expect_congr rfl
    intro i _
    rw [box_origin, re_avg]
  have hcs := norm_expect_mul_star_sq_le f (fun x => star (𝔼 i ∈ S, V i x))
  simp only [star_star, norm_star] at hcs
  have hmax : (𝔼 x, ‖f x‖ ^ 2) ≤ 1 :=
    Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  rw [he]
  refine (sq_re_le_sq_norm _).trans (hcs.trans ?_)
  refine (mul_le_of_le_one_left (Finset.expect_nonneg fun _ _ => sq_nonneg _) hmax).trans_eq ?_
  simp only [avg_norm_sq]
  rw [avg_cycle Finset.univ S S]
  apply Finset.expect_congr rfl
  intro i _
  apply Finset.expect_congr rfl
  intro j _
  simp only [V, star_avg, Finset.expect_mul_expect, re_avg]
  rw [avg_cycle Finset.univ (pairs (Q i)) (pairs (Q j))]
  simp only [leaf_cross]

/-- Before invoking coprimality, the new direction is the difference
    of an independent step from each of the two labels. -/
theorem merge_difference (S : Finset I) (hS : S.Nonempty) (Q : I → Dir G)
    (t : ℕ) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 i ∈ S, box (List.replicate (t + 1) (Q i)) f) ^ (2 * 2 ^ (t + t)) ≤
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 a ∈ pairs (Q i), 𝔼 b ∈ pairs (Q j),
        box (List.replicate t (Q i) ++ List.replicate t (Q j))
          (multiplicativeDerivative f (step b - step a)) := by
  let A : I → List (Dir G) := fun i => List.replicate t (Q i)
  simp only [List.replicate_succ (n := t)]
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) (drop_origin S Q A hf) _).trans ?_
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro i _
  refine (avg_pow S hS _ _).trans ?_
  apply Finset.expect_le_expect
  intro j _
  refine (avg_pow _ (pairs_ne (Q i)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro a _
  refine (avg_pow _ (pairs_ne (Q j)) _ _).trans ?_
  apply Finset.expect_le_expect
  intro b _
  simpa only [A, List.length_replicate] using
    corner_bound (A i) (A j) hf (step a) (step b)

end Chowla.Witness
