module

public import Chowla.OrbitNet.Grid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Polynomial trajectories in real coordinates

Here the dependence of the observable on the radius of the coordinate
box is allowed to be polynomial. This accommodates the BCH metric. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped BigOperators

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M : ℝ} {s h t : ℕ}

def trajectory (f : Fin (s+1) × ι → ℝ) (t : ℕ) (i : ι) :=
  ∑ j : Fin (s+1), (t:ℝ)^j.val * f (j,i)

omit [Fintype ι] in
theorem trajectory_bound (hh : 2 ≤ h) (ht : t < h)
    {f : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j| ≤ M) (i : ι) :
    |trajectory f t i| ≤ (s+1:ℝ)*(h:ℝ)^s*M := by
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), (h:ℝ)^s*M := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)^j.val)]
      have hj : j.val ≤ s := by omega
      exact mul_le_mul ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht.le) _).trans
        (pow_le_pow_right₀ hh' hj)) (hf _) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

omit [Fintype ι] in
theorem trajectory_close (hh : 2 ≤ h) (ht : t < h) {δ : ℝ}
    {f g : Fin (s+1) × ι → ℝ} (hf : ∀ j, |f j - g j| ≤ δ) (i : ι) :
    |trajectory f t i - trajectory g t i| ≤ (s+1:ℝ)*(h:ℝ)^s*δ := by
  have hfg := trajectory_bound hh ht (f := fun j => f j - g j) hf i
  simpa only [trajectory,mul_sub,sum_sub_distrib] using hfg

/-- A box of radius B contributes a factor of at most A B^r to the
observable error. Both the dimension and the degree are fixed. -/
theorem trajectory_labels (v : X → ℤ → ℂ) (f : X → Fin (s+1) × ι → ℝ)
    (hM : 0 < M) (hf : ∀ x j, |f x j| ≤ M) {A : ℝ} (hA : 0 ≤ A) (r : ℕ)
    (hv : ∀ x y (t : ℕ) (B ε : ℝ), 1 ≤ B → 0 < ε →
      (∀ i, |trajectory (f x) t i| ≤ B) → (∀ i, |trajectory (f y) t i| ≤ B) →
      (∀ i, |trajectory (f x) t i - trajectory (f y) t i| ≤ ε) →
      ‖v x t - v y t‖ ≤ A * B^r * ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let L : ℝ := (s+1:ℝ)*M + 1
  have hL : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  let A' := A*L^r*(s+1)
  have hL' := zero_lt_one.trans_le hL
  have ha : 0 ≤ A' := by unfold A'; positivity
  refine polynomial_labels v f hM hf (A := A'+1)
    (le_add_of_nonneg_left ha) (s*r+s) ?_
  intro h hh δ hδ x y hxy t ht
  have hh' : 1 ≤ (h:ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh₀ := zero_lt_one.trans_le hh'
  have hb : 1 ≤ L*(h:ℝ)^s := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hh')
  have hu (z : X) (i : ι) : |trajectory (f z) t i| ≤ L*(h:ℝ)^s := by
    refine (trajectory_bound hh ht (hf z) i).trans ?_
    unfold L
    linarith only [pow_nonneg hh₀.le s]
  refine (hv x y t _ _ hb (by positivity : 0 < (s+1:ℝ) * (h:ℝ)^s * δ)
    (hu x) (hu y) (trajectory_close hh ht hxy)).trans ?_
  calc
    _ = A' * (h:ℝ)^(s*r+s) * δ := by
      unfold A'
      rw [pow_add, pow_mul, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hδ.le

end Chowla.OrbitNet
