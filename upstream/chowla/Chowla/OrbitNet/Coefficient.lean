module

public import Chowla.OrbitNet.Trajectory
public import OAI.Combinatorics.Progressions.Polynomial.VectorPolynomialReconstruction

/-! # The real coordinate array of a vector polynomial -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial Finset
open scoped BigOperators Classical

namespace Chowla.OrbitNet

variable {V ι X : Type*} [AddCommGroup V] [Module ℚ V] {s : ℕ}

private theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem univariate_sum (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) :
    p = ∑ j : Fin (s+1), monomial (R := ℚ) (Finsupp.single () j.val)
      (coefficients p (Finsupp.single () j.val)) := by
  apply coefficients.injective
  rw [map_sum]
  ext α
  simp only [coefficients_monomial, Finsupp.finsetSum_apply]
  have hne (j : Fin (s+1)) (hj : j.val ≠ α ()) : Finsupp.single () j.val ≠ α := by
    intro h
    exact hj (by simpa using DFunLike.congr_fun h ())
  by_cases h : α () ≤ s
  · let i : Fin (s+1) := ⟨α (),by omega⟩
    rw [sum_eq_single i]
    · change coefficients p α = Finsupp.single (Finsupp.single () (α ()))
        (coefficients p (Finsupp.single () (α ()))) α
      rw [unit_single, Finsupp.single_eq_same]
    · intro j _ hj
      exact Finsupp.single_eq_of_ne (hne j (fun e => hj (Fin.ext e))).symm
    · simp
  · have hw : s < Finsupp.weight (fun _ : Unit => 1) α := by
      conv_rhs => rw [← unit_single α, Finsupp.weight_single]
      simpa using lt_of_not_ge h
    rw [hp _ hw]
    symm
    exact sum_eq_zero fun j _ => Finsupp.single_eq_of_ne (hne j (by omega)).symm

variable [Module ℝ V]

def coeffArray (s : ℕ) (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (j : Fin (s+1) × ι) : ℝ :=
  e.repr (coefficients p (Finsupp.single () j.1.val)) j.2

theorem eval_coordinates (e : Module.Basis ι ℝ V) (p : VectorPolynomial Unit ℚ V)
    (hp : DegreeLE (fun _ => 1) s p) (t : ℕ) (i : ι) :
    e.repr (eval (fun _ => ((t:ℤ):ℚ)) p) i = trajectory (coeffArray s e p) t i := by
  conv_lhs => rw [univariate_sum p hp]
  simp only [map_sum,Finsupp.finsetSum_apply,trajectory,coeffArray]
  refine sum_congr rfl fun j _ => ?_
  rw [eval_monomial, Finsupp.prod_single_index (by simp), map_rat_smul, Finsupp.smul_apply,
    Rat.smul_def, Rat.cast_pow, Rat.cast_intCast, Int.cast_natCast]

/-- Sequence families represented by one polynomially Lipschitz
observable and uniformly bounded univariate vector polynomials. The
representatives can be chosen separately for every parameter. -/
theorem labels_of_representatives [Fintype ι] (e : Module.Basis ι ℝ V)
    (v : X → ℤ → ℂ) (F : V → ℂ) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hF : ∀ x y : V, ∀ B ε : ℝ, 1 ≤ B → 0 < ε →
      (∀ i, |e.repr x i| ≤ B) → (∀ i, |e.repr y i| ≤ B) →
      (∀ i, |e.repr x i - e.repr y i| ≤ ε) → ‖F x - F y‖ ≤ A * B^r * ε)
    {M : ℝ} (hM : 0 < M)
    (hp : ∀ x : X, ∃ p : VectorPolynomial Unit ℚ V,
      DegreeLE (fun _ => 1) s p ∧ (∀ t : ℤ, v x t = F (eval (fun _ => (t:ℚ)) p)) ∧
      ∀ α : Unit →₀ ℕ, ∀ i : ι, |e.repr (coefficients p α) i| ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, Real.log n ≤ C * (1 + Real.log h + Real.log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  choose p hdeg hval hcoeff using hp
  refine trajectory_labels v (fun x => coeffArray s e (p x)) hM
    (fun x j => hcoeff x _ _) hA r ?_
  intro x y t B ε hB hε hx hy hxy
  rw [hval, hval]
  refine hF _ _ _ _ hB hε ?_ ?_ ?_
  · intro i
    rw [eval_coordinates _ _ (hdeg x)]
    exact hx i
  · intro i
    rw [eval_coordinates _ _ (hdeg y)]
    exact hy i
  · intro i
    rw [eval_coordinates _ _ (hdeg x), eval_coordinates _ _ (hdeg y)]
    exact hxy i

end Chowla.OrbitNet
