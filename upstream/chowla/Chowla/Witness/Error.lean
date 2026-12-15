module

public import Chowla.Witness.Recursion

/-! # Boundary error when transferring row powers

The distribution of differences of two multiples differs from the
constant density on centered multiples by O((N/L)^2) in total variation
on the short window. Keeping the support factor at each step supplies
an extra N/L in the final estimate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

theorem ideal_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |ideal L p h|) ≤ 3 * ((N : ℝ) / L) := by
  refine le_trans (le_of_eq ?_) (ideal_mass hp hpn hl)
  apply Finset.sum_congr rfl
  intro h _
  exact abs_of_nonneg (by unfold ideal; split <;> positivity)

theorem mu_abs_mass (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L) :
    (∑ h ∈ short L N, |mu L p h|) ≤ 103 * ((N : ℝ) / L) := by
  have hu : (N : ℝ) / L ≤ 1 := by
    rw [div_le_one (by exact_mod_cast NeZero.pos L)]
    exact_mod_cast (by omega : N ≤ L)
  calc
    _ ≤ ∑ h ∈ short L N, (|mu L p h - ideal L p h| + |ideal L p h|) := by
      apply Finset.sum_le_sum
      intro h _
      exact le_trans (le_of_eq (by rw [sub_add_cancel])) (abs_add_le _ _)
    _ ≤ 100 * ((N : ℝ) / L)^2 + 3 * ((N : ℝ) / L) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (mu_distance hp hpn hl) (ideal_abs_mass hp hpn hl)
    _ ≤ _ := by nlinarith [show 0 ≤ (N : ℝ) / L by positivity]

omit [NeZero L] in
theorem abs_sum_weights {X : Type*} (A : Finset X) (w v : X → ℝ) {a b : ℝ}
    (ha : (∑ i ∈ A, |w i|) ≤ a) (hb : 0 ≤ b) (hv : ∀ i ∈ A, |v i| ≤ b) :
    |∑ i ∈ A, w i * v i| ≤ a * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha hb)
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)

theorem grid_bound (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f| ≤ 103^s * ((N : ℝ) / L)^(s+1) := by
  induction s generalizing f with
  | zero =>
    rw [gridPower, List.replicate_zero, box_nil, Fintype.expect_eq_sum_div_card, ZMod.card,
      placed_sum hf hl, abs_div, abs_of_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L), pow_zero, one_mul, pow_one]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
        (Complex.abs_re_le_norm _).trans (hu i)
      _ = N := by simp
  | succ s ih =>
    rw [gridPower_succ hf hl]
    refine le_trans (abs_sum_weights _ _ _ (mu_abs_mass hp hpn hl)
      (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity) (fun h _ =>
        ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))) ?_
    rw [pow_succ 103, pow_succ _ (s+1)]
    exact le_of_eq (by ring)

def leakage : ℕ → ℝ
  | 0 => 0
  | s + 1 => 100 * 103^s + 3 * leakage s

omit [NeZero L] in
theorem leakage_nonneg (s : ℕ) : 0 ≤ leakage s := by
  induction s with
  | zero => exact le_rfl
  | succ s ih => rw [leakage]; positivity

/-- Compare local row moments and the cyclic box at the same order. -/
theorem power_error (hp : 0 < p) (hpn : p ≤ N) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (s : ℕ) :
    |gridPower s L p f - rowPower s L p f| ≤ leakage s * ((N : ℝ) / L)^(s+2) := by
  induction s generalizing f with
  | zero => simp only [power_zero hf hl hp, sub_self, abs_zero, leakage, zero_mul, le_refl]
  | succ s ih =>
    let g : ZMod L → ℝ := fun h => gridPower s L p (multiplicativeDerivative f h.valMinAbs)
    let r : ZMod L → ℝ := fun h => rowPower s L p (multiplicativeDerivative f h.valMinAbs)
    have he : gridPower (s + 1) L p f - rowPower (s + 1) L p f =
        (∑ h ∈ short L N, (mu L p h - ideal L p h) * g h) +
        ∑ h ∈ short L N, ideal L p h * (g h - r h) := by
      rw [gridPower_succ hf hl, rowPower_succ hf hl hp, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro h _
      unfold g r
      ring
    rw [he]
    have hn := leakage_nonneg s
    have h₁ := abs_sum_weights (short L N) (fun h => mu L p h - ideal L p h) g
      (mu_distance hp hpn hl) (b := 103^s * ((N : ℝ) / L)^(s+1)) (by positivity)
      (fun h _ => grid_bound hp hpn hl (support_derivative hf _)
        (multiplicativeDerivative_norm_le_one f hu _) s)
    have h₂ := abs_sum_weights (short L N) (ideal L p) (fun h => g h - r h)
      (ideal_abs_mass hp hpn hl) (b := leakage s * ((N : ℝ) / L)^(s+2)) (by positivity)
      (fun h _ => ih (support_derivative hf _) (multiplicativeDerivative_norm_le_one f hu _))
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
    rw [leakage]
    exact le_of_eq (by ring)

end Chowla.Witness
