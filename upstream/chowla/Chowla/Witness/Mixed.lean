module

public import Chowla.Witness.Box

/-! # One distinguished vertex in a pair of boxes -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating product over all vertices except the origin. -/
def puncture (f : G → ℂ) : List G → G → ℂ
  | [], _ => 1
  | h :: hs, x => puncture f hs x * star (cubeProduct f hs (x + h))

omit [Fintype G] in
theorem cube_puncture (f : G → ℂ) (hs : List G) (x : G) :
    cubeProduct f hs x = f x * puncture f hs x := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih => rw [cubeProduct_cons, ih, puncture, mul_assoc]

omit [Fintype G] in
theorem puncture_derivative (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture (multiplicativeDerivative f t) hs x =
      puncture f hs x * star (puncture f hs (x + t)) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_derivative, puncture, puncture, add_right_comm x t h]
    simp only [star_mul, star_star]
    ring

omit [Fintype G] in
theorem puncture_star (f : G → ℂ) (hs : List G) (x : G) :
    puncture (fun y => star (f y)) hs x = star (puncture f hs x) := by
  induction hs with
  | nil => simp [puncture]
  | cons h hs ih =>
    rw [puncture, ih, cubeProduct_star, puncture, star_mul, mul_comm]

omit [Fintype G] in
theorem puncture_cons (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    puncture f (t :: hs) x =
      star (f (x + t)) * puncture (multiplicativeDerivative f t) hs x := by
  rw [puncture, puncture_derivative, cube_puncture, star_mul]
  ring

/-- The two independent families of directions share exactly one vertex.
    Its function is z, and off that vertex the families carry f and g. -/
def mixed (A B : List (Dir G)) (z f g : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 s ∈ draws B,
    𝔼 x, (z x * puncture f (steps r) x * puncture g (steps s) x).re

theorem mixed_swap (A B : List (Dir G)) (z f g : G → ℂ) :
    mixed A B z f g = mixed B A z g f := by
  unfold mixed
  rw [Finset.expect_comm]
  simp only [mul_right_comm (z _) (puncture f _ _) (puncture g _ _)]

theorem mixed_step_fixed (Q : Dir G) (u v : List G) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (z x * puncture f (step p :: u) x * puncture g v x).re)^2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x,
        (multiplicativeDerivative z (step p) x *
          puncture (multiplicativeDerivative f (step p)) u x *
          puncture (multiplicativeDerivative g (step p)) v x).re := by
  let A := fun x => z x * puncture f u x * puncture g v x
  have he (p : G × G) (x : G) : z x * puncture f (step p :: u) x * puncture g v x =
      A x * star (cubeProduct f u (x + step p)) := by
    rw [puncture]
    unfold A
    ring
  simp only [he]
  refine (drop_side Q A (cubeProduct f u) (cubeProduct_norm_le_one f hf u)).trans_eq ?_
  apply Finset.expect_congr rfl
  intro p _
  apply Finset.expect_congr rfl
  intro x _
  rw [puncture_derivative, puncture_derivative]
  congr 1
  simp only [multiplicativeDerivative, A, star_mul]
  ring

/-- Remove one bounded face, with all other directions held fixed. -/
theorem mixed_step (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) :
    mixed (Q :: A) B z f g ^ 2 ≤
      𝔼 p ∈ pairs Q, mixed A B (multiplicativeDerivative z (step p))
        (multiplicativeDerivative f (step p)) (multiplicativeDerivative g (step p)) := by
  unfold mixed
  rw [avg_draws_cons Q A (fun hs =>
    𝔼 s ∈ draws B, 𝔼 x, (z x * puncture f hs x * puncture g (steps s) x).re)]
  rw [avg_cycle (pairs Q) (draws A) (draws B), avg_cycle (pairs Q) (draws A) (draws B)]
  refine (avg_sq _ (draws_ne A) _).trans ?_
  apply Finset.expect_le_expect
  intro r _
  refine (avg_sq _ (draws_ne B) _).trans ?_
  exact Finset.expect_le_expect fun s _ => mixed_step_fixed Q (steps r) (steps s) z f g hf

theorem mixed_cons (Q : Dir G) (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1)
    (ih : ∀ t : G, (mixed A B (multiplicativeDerivative z t)
        (multiplicativeDerivative f t) (multiplicativeDerivative g t)) ^
          (2 ^ (A.length + B.length)) ≤ box (A ++ B) (multiplicativeDerivative z t)) :
    mixed (Q :: A) B z f g ^ (2 ^ ((Q :: A).length + B.length)) ≤ box ((Q :: A) ++ B) z := by
  rw [List.length_cons, Nat.add_right_comm A.length 1 B.length,
    pow_succ', pow_mul, List.cons_append, box_cons]
  refine (pow_le_pow_left₀ (sq_nonneg _) (mixed_step Q A B z f g hf) _).trans ?_
  refine (avg_pow _ (pairs_ne Q) _ _).trans ?_
  exact Finset.expect_le_expect fun p _ => ih (step p)

/-- One-vertex Gowers–Cauchy–Schwarz for the two independent families.
    The result includes the empty family case, where both sides are signed. -/
theorem mixed_bound (A B : List (Dir G)) (z f g : G → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ x, ‖g x‖ ≤ 1) :
    mixed A B z f g ^ (2 ^ (A.length + B.length)) ≤ box (A ++ B) z := by
  induction A generalizing z f g with
  | nil =>
    induction B generalizing z f g with
    | nil => simp [mixed, draws, steps, puncture]
    | cons Q B ih =>
      rw [mixed_swap, Nat.add_comm ([] : List (Dir G)).length, List.nil_append]
      have hstep (t : G) := ih (multiplicativeDerivative z t) (multiplicativeDerivative f t)
        (multiplicativeDerivative g t) (multiplicativeDerivative_norm_le_one f hf t)
        (multiplicativeDerivative_norm_le_one g hg t)
      have hswap (t : G) : mixed B [] (multiplicativeDerivative z t)
          (multiplicativeDerivative g t) (multiplicativeDerivative f t) ^
          (2 ^ (B.length + ([] : List (Dir G)).length)) ≤
          box (B ++ []) (multiplicativeDerivative z t) := by
        rw [mixed_swap]
        simpa only [List.length_nil, zero_add, add_zero, List.nil_append, List.append_nil]
          using hstep t
      simpa only [List.append_nil] using mixed_cons Q B [] z g f hg hswap
  | cons Q A ih =>
    apply mixed_cons Q A B z f g hf
    intro t
    exact ih _ _ _ (multiplicativeDerivative_norm_le_one f hf t)
      (multiplicativeDerivative_norm_le_one g hg t)

end Chowla.Witness
