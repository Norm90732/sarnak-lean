module

public import Chowla.Witness.Directions

/-! # Alternating box averages and uniform directions -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The alternating cube average with independent difference directions.
    The empty cube has value the real part of the ordinary mean. -/
def box (A : List (Dir G)) (f : G → ℂ) : ℝ :=
  𝔼 r ∈ draws A, 𝔼 x, (cubeProduct f (steps r) x).re

@[simp] theorem box_nil (f : G → ℂ) : box [] f = 𝔼 x, (f x).re := by
  simp [box, draws, steps]

theorem box_cons (Q : Dir G) (A : List (Dir G)) (f : G → ℂ) :
    box (Q :: A) f = 𝔼 p ∈ pairs Q, box A (multiplicativeDerivative f (step p)) := by
  unfold box
  rw [avg_draws_cons Q A (fun hs => 𝔼 x, (cubeProduct f hs x).re)]
  simp only [cubeProduct_cons_eq_derivative]

theorem box_append (A B : List (Dir G)) (f : G → ℂ) :
    box (A ++ B) f = 𝔼 r ∈ draws A, box B (cubeProduct f (steps r)) := by
  induction A generalizing f with
  | nil =>
    have he : cubeProduct f [] = f := funext (cubeProduct_nil f)
    simp [draws, steps, he]
  | cons Q A ih =>
    rw [List.cons_append, box_cons,
      avg_draws_cons Q A (fun hs => box B (cubeProduct f hs))]
    apply Finset.expect_congr rfl
    intro p _
    rw [ih]
    apply Finset.expect_congr rfl
    intro r _
    exact congrArg (box B) (funext (cubeProduct_cons_eq_derivative f _ _)).symm

theorem box_perm {A B : List (Dir G)} (h : A.Perm B) (f : G → ℂ) :
    box A f = box B f := by
  induction h generalizing f with
  | nil => rfl
  | cons Q _ ih => simp only [box_cons, ih]
  | swap Q R A =>
    simp only [box_cons]
    rw [Finset.expect_comm]
    apply Finset.expect_congr rfl
    intro a _
    apply Finset.expect_congr rfl
    intro b _
    rw [multiplicativeDerivative_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ f).trans (ih₂ f)

theorem box_singleton (Q : Dir G) (f : G → ℂ) :
    box [Q] f = 𝔼 x, ‖𝔼 a ∈ Q.val, f (x + a)‖ ^ 2 := by
  simp only [box_cons, box_nil]
  exact re_square Q f

theorem box_nonneg {A : List (Dir G)} (hA : A ≠ []) (f : G → ℂ) :
    0 ≤ box A f := by
  cases A with
  | nil => exact absurd rfl hA
  | cons Q A =>
    have he : (Q :: A).Perm (A ++ [Q]) := List.perm_append_comm (l₁ := [Q])
    rw [box_perm he, box_append]
    apply Finset.expect_nonneg
    intro r _
    rw [box_singleton]
    exact Finset.expect_nonneg fun _ _ => sq_nonneg _

theorem box_le_one (A : List (Dir G)) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    box A f ≤ 1 := by
  apply Finset.expect_le (draws_ne A)
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact (Complex.re_le_norm _).trans (cubeProduct_norm_le_one f hf _ _)

theorem box_star (A : List (Dir G)) (f : G → ℂ) :
    box A (fun x => star (f x)) = box A f := by
  simp only [box, cubeProduct_star]
  simp only [Complex.star_def, Complex.conj_re]

omit [Fintype G] in
theorem cube_translate (f : G → ℂ) (t : G) (hs : List G) (x : G) :
    cubeProduct (fun y => f (y + t)) hs x = cubeProduct f hs (x + t) := by
  induction hs generalizing x with
  | nil => simp
  | cons h hs ih =>
    simp only [cubeProduct_cons, ih]
    rw [add_right_comm x h t]

theorem box_translate (A : List (Dir G)) (f : G → ℂ) (t : G) :
    box A (fun x => f (x + t)) = box A f := by
  simp only [box, cube_translate]
  apply Finset.expect_congr rfl
  intro r _
  exact Fintype.expect_equiv (Equiv.addRight t) _ _ (fun _ => rfl)

theorem box_cross (A : List (Dir G)) (f : G → ℂ) (h k : G) :
    box A (fun x => star (f (x + h)) * f (x + k)) =
      box A (multiplicativeDerivative f (k - h)) := by
  have he : (fun x => star (f (x + h)) * f (x + k)) =
      (fun x => star (multiplicativeDerivative f (k - h) (x + h))) := by
    funext x
    simp only [multiplicativeDerivative, star_mul, star_star]
    rw [show x + h + (k - h) = x + k by abel, mul_comm]
  rw [he, box_star, box_translate]

/-- A uniform direction. -/
def full (G : Type*) [Fintype G] [Nonempty G] : Dir G := ⟨Finset.univ, Finset.univ_nonempty⟩

theorem box_full (A : List (Dir G)) (f : G → ℂ) :
    box (full G :: A) f = 𝔼 t, box A (multiplicativeDerivative f t) := by
  rw [box_cons, pairs, Finset.expect_product, Finset.expect_comm]
  change (𝔼 a, 𝔼 b, box A (multiplicativeDerivative f (a - b))) = _
  exact expect_pair_sub_real (fun t => box A (multiplicativeDerivative f t))

theorem box_uniform (n : ℕ) (f : G → ℂ) :
    box (List.replicate n (full G)) f = (gowersMoment n f).re := by
  induction n generalizing f with
  | zero => simp [gowersMoment]
  | succ n ih =>
    rw [List.replicate_succ, box_full, gowersMoment, expect_re]
    simp only [ih]

theorem box_uniform_pow (n : ℕ) (hn : 0 < n) (f : G → ℂ) :
    box (List.replicate n (full G)) f = gowersNorm n f ^ (2 ^ n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [box_uniform, gowersNorm_pow]

end Chowla.Witness
