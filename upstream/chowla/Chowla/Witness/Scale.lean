module

public import Chowla.Witness.Stages
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exponential calibration of the dyadic witness -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

theorem exp_neg_le_dyadic {u : ℕ} {x : ℝ} (h : (u : ℝ) ≤ x) :
    exp (-x) ≤ (2⁻¹:ℝ)^u := by
  rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_exp, Real.log_pow, Real.log_inv, mul_neg,
    neg_le_neg_iff]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)] :
      Real.log 2 ≤ 1)).trans h

theorem dyadic_le_exp_neg {u : ℕ} {x : ℝ} (h : 2*x ≤ (u : ℝ)) :
    (2⁻¹:ℝ)^u ≤ exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  have hl : Real.log (2⁻¹:ℝ) ≤ -(1/2:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg u)]

theorem dyadic_le_length {u H : ℕ} {x : ℝ} (hu : (u : ℝ) ≤ x)
    (hh : exp x ≤ H) : 2^u ≤ H := by
  have h : (2:ℝ)^u ≤ H := by
    have he : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    calc
      (2:ℝ)^u ≤ (exp 1)^u := pow_le_pow_left₀ (by norm_num) he _
      _ = exp u := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ exp x := Real.exp_le_exp.mpr hu
      _ ≤ H := hh
  exact_mod_cast h

/-- Express the local precision as an integer number of binary digits. -/
theorem binary_precision (s : ℕ) {c : ℕ} (hc : 2 ≤ c) {p : ℝ} (hp : 0 ≤ p) :
    ∃ u : ℕ, (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      (u:ℝ) + 1 ≤ (2 * (2:ℝ)^s + 4) * (p + c)^c := by
  let x := (p + c)^c
  let n := (2:ℝ)^s
  let u := ⌈2 * (n*x + p)⌉₊
  have h₀ : (1:ℝ) ≤ p + c := by
    have : (2:ℝ) ≤ c := by exact_mod_cast hc
    linarith
  have h₁ : p + c ≤ x := by
    simpa only [pow_one] using pow_le_pow_right₀ h₀ (show 1 ≤ c by omega)
  have hx : 1 ≤ x := h₀.trans h₁
  have hn : 0 < n := by unfold n; positivity
  refine ⟨u, ?_, ?_⟩
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_pow, Nat.cast_ofNat, mul_neg,
      ← neg_add]
    exact dyadic_le_exp_neg (Nat.le_ceil _)
  · have hu : (u:ℝ) < 2 * (n*x+p) + 1 := Nat.ceil_lt_add_one (by positivity)
    have hpc : p ≤ x := (le_add_of_nonneg_right (Nat.cast_nonneg c)).trans h₁
    change (u:ℝ) + 1 ≤ (2*n+4)*x
    linarith

/-- One polynomial in the input precision controls the column lengths,
    the sieve cutoff and the final inverse correlation. -/
theorem precision_bound (s A : ℕ) {c : ℕ} (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ∃ u : ℕ,
      (2⁻¹:ℝ)^u ≤ exp (-((p + c)^c))^(2^s) * exp (-p) ∧
      ((A * (u+1)^2 : ℕ) : ℝ) ≤ (p + C)^C := by
  let K : ℕ := A*(2*2^s+4)^2
  let C : ℕ := K+c*2+1
  have hC : 2 ≤ C := by unfold C; omega
  refine ⟨C,hC,?_⟩
  intro p hp
  obtain ⟨u,hu,hub⟩ := binary_precision s hc hp
  refine ⟨u,hu,?_⟩
  have hk : (K : ℝ) ≤ p + C := by
    have h : (K:ℝ) ≤ C := by exact_mod_cast (show K ≤ C by unfold C; omega)
    exact h.trans (le_add_of_nonneg_left hp)
  have hcc : (c:ℝ) ≤ C := by exact_mod_cast (show c ≤ C by unfold C; omega)
  have h₁ : (1:ℝ) ≤ p + C := by
    have : (2:ℝ) ≤ C := by exact_mod_cast hC
    linarith
  calc
    _ = (A:ℝ)*((u:ℝ)+1)^2 := by push_cast; rfl
    _ ≤ (A:ℝ) * ((2*(2:ℝ)^s+4)*(p+c)^c)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hub _) (Nat.cast_nonneg _)
    _ = (K:ℝ)*(p+c)^(c*2) := by unfold K; push_cast; rw [pow_mul]; ring
    _ ≤ (p+C)*(p+C)^(c*2) :=
      mul_le_mul hk (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hcc) _)
        (by positivity) (by positivity)
    _ = (p+C)^(c*2+1) := (pow_succ' _ _).symm
    _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold C; omega)

end Chowla.Witness
