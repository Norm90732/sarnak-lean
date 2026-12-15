module

public import OAI.Combinatorics.Progressions.Estimates.BooleanCubeProduct

/-! # Independent directions and one Cauchy–Schwarz step

Each direction is the difference of two independent uniform samples
from a nonempty finite set. Keeping the pairs, even when differences
coincide, retains the exact multiplicities.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

section Means

variable {X Y Z : Type*}

theorem re_avg (A : Finset X) (F : X → ℂ) :
    (𝔼 x ∈ A, F x).re = 𝔼 x ∈ A, (F x).re := by
  simp [Finset.expect_eq_sum_div_card]

theorem star_avg (A : Finset X) (F : X → ℂ) :
    star (𝔼 x ∈ A, F x) = 𝔼 x ∈ A, star (F x) := by
  simp [Finset.expect_eq_sum_div_card]

theorem avg_norm_sq (A : Finset X) (F : X → ℂ) :
    ‖𝔼 x ∈ A, F x‖ ^ 2 = 𝔼 x ∈ A, 𝔼 y ∈ A, (F x * star (F y)).re := by
  rw [← mul_star_re_eq_norm_sq, star_avg, Finset.expect_mul_expect]
  simp only [re_avg]

theorem avg_sq (A : Finset X) (ha : A.Nonempty) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ 2 ≤ 𝔼 x ∈ A, f x ^ 2 := by
  have h := Finset.expect_mul_sq_le_sq_mul_sq A f (fun _ => (1 : ℝ))
  simpa [Finset.expect_const ha] using h

/-- Signed Jensen for exponents 1, 2, 4, ... -/
theorem avg_pow (A : Finset X) (ha : A.Nonempty) (n : ℕ) (f : X → ℝ) :
    (𝔼 x ∈ A, f x) ^ (2 ^ n) ≤ 𝔼 x ∈ A, f x ^ (2 ^ n) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ' (2 : ℕ) n, pow_mul]
    exact (pow_le_pow_left₀ (sq_nonneg _) (avg_sq A ha f) _).trans (ih fun x => f x ^ 2)

theorem avg_cycle {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (A : Finset X) (B : Finset Y) (C : Finset Z) (F : X → Y → Z → M) :
    (𝔼 x ∈ A, 𝔼 y ∈ B, 𝔼 z ∈ C, F x y z) =
      𝔼 y ∈ B, 𝔼 z ∈ C, 𝔼 x ∈ A, F x y z := by
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro y _
  exact Finset.expect_comm _ _ _

theorem sq_re_le_sq_norm (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

end Means

/-- Sample a direction from a nonempty finite set. -/
abbrev Dir (G : Type*) := {Q : Finset G // Q.Nonempty}

variable {G : Type*}

def pairs (Q : Dir G) : Finset (G × G) := Q.val ×ˢ Q.val

theorem pairs_ne (Q : Dir G) : (pairs Q).Nonempty :=
  Q.property.product Q.property

def draws : List (Dir G) → Finset (List (G × G))
  | [] => {[]}
  | Q :: A => (pairs Q ×ˢ draws A).image (fun p => p.1 :: p.2)

theorem draws_ne (A : List (Dir G)) : (draws A).Nonempty := by
  induction A with
  | nil => exact ⟨[], by simp [draws]⟩
  | cons Q A ih =>
    rw [draws]
    exact ((pairs_ne Q).product ih).image _

variable [AddCommGroup G]

def step (p : G × G) : G := p.2 - p.1

def steps (ps : List (G × G)) : List G := ps.map step

theorem avg_draws_cons {M : Type*} [AddCommMonoid M] [Module ℚ≥0 M]
    (Q : Dir G) (A : List (Dir G)) (F : List G → M) :
    (𝔼 d ∈ draws (Q :: A), F (steps d)) =
      𝔼 p ∈ pairs Q, 𝔼 d ∈ draws A, F (step p :: steps d) := by
  have hin : Function.Injective (fun p : (G × G) × List (G × G) => p.1 :: p.2) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simpa using h
  rw [draws, Finset.expect_image hin.injOn, Finset.expect_product]
  rfl

variable [Fintype G]

/-- The law of a sampled difference can be represented by two independent
    translates of a common uniform origin. -/
theorem re_shift (Q : Dir G) (A B : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) =
      (𝔼 x, (𝔼 a ∈ Q.val, A (x + a)) * star (𝔼 b ∈ Q.val, B (x + b))).re := by
  simp only [star_avg, Finset.expect_mul_expect, re_avg]
  rw [pairs, Finset.expect_product, avg_cycle Finset.univ Q.val Q.val]
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro b _
  symm
  apply Fintype.expect_equiv (Equiv.addRight a)
  intro x
  simp only [Equiv.coe_addRight, step]
  rw [show x + a + (b - a) = x + b by abel]

theorem re_square (Q : Dir G) (A : G → ℂ) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re) =
      𝔼 x, ‖𝔼 a ∈ Q.val, A (x + a)‖ ^ 2 := by
  unfold multiplicativeDerivative
  rw [re_shift Q A A]
  simp only [re_avg, mul_star_re_eq_norm_sq]

/-- Remove the bounded side of one direction. -/
theorem drop_side (Q : Dir G) (A B : G → ℂ) (hB : ∀ x, ‖B x‖ ≤ 1) :
    (𝔼 p ∈ pairs Q, 𝔼 x, (A x * star (B (x + step p))).re) ^ 2 ≤
      𝔼 p ∈ pairs Q, 𝔼 x, (multiplicativeDerivative A (step p) x).re := by
  rw [re_shift, re_square]
  refine (sq_re_le_sq_norm _).trans ?_
  refine (norm_expect_mul_star_sq_le _ _).trans ?_
  apply mul_le_of_le_one_right (Finset.expect_nonneg fun _ _ => sq_nonneg _)
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  apply pow_le_one₀ (norm_nonneg _)
  exact (RCLike.norm_expect_le (K := ℂ)).trans
    (Finset.expect_le Q.property fun _ _ => hB _)

end Chowla.Witness
