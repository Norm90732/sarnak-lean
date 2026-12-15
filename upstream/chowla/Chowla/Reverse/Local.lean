module

public import Chowla.Reverse.Dyadic
public import Chowla.Reverse.Gowers

/-! # Ordinary Chowla implies local Gowers uniformity

For each fixed length only finitely many cubes occur. On cubes with distinct
vertices the start average tends to zero by Chowla. The proportion of the other
cubes tends to zero with length. Jensen's inequality removes the Gowers power.
-/

@[expose] public section
open Filter
open scoped Topology Classical
namespace Chowla
namespace Reverse

/-- Upper bound for a dyadic average with explicit error from repeated vertices. -/
theorem eventually_power_le (hc : ShiftChowla) {j H : ℕ} (hj : 0 < j) (hH : 0 < H)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, dyadic X (blockNorm j H) ^ (2 ^ j) ≤
      δ + ((diagonals j H).card : ℝ) / Nat.card (Cube j H) := by
  have ht : ∀ᶠ X : ℕ in atTop, ∀ p : Cube j H, dyadic X (term p) ≤
      δ + (if ¬ Function.Injective (vertex p) then (1 : ℝ) else 0) := by
    refine eventually_all.mpr fun p => ?_
    by_cases hp : Function.Injective (vertex p)
    · simp only [hp, not_true_eq_false, ↓reduceIte, add_zero]
      exact eventually_dyadic_le (term_limit hc hp) hδ
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
      rw [ite_eq_left hp]
      exact (dyadic_le_one hX (fun n _ => term_le_one p n)).trans (le_add_of_nonneg_left hδ.le)
  filter_upwards [eventually_gt_atTop (0 : ℕ), ht] with X hX hx
  refine (dyadic_pow_le hX (blockNorm_nonneg hj H) (2 ^ j)).trans ?_
  simp_rw [blockNorm_pow hj]
  rw [dyadic_div, dyadic_sum]
  have hn := card_cube_pos j hH
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun p _ => hx p)) hn.le).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, Finset.sum_boole, add_div, mul_div_cancel_left₀ _ hn.ne']
  rfl

end Reverse

open Reverse in
/-- The forward implication of the local criterion for arbitrary fixed order. -/
theorem ShiftChowla.localUniformity (hc : ShiftChowla) : LocalUniformity := by
  intro j hj ε hε
  let δ := ε ^ (2 ^ j) / 2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_diagonals_lt j hδ] with H hH hsmall
  filter_upwards [eventually_power_le hc (show 0 < j by omega) hH hδ] with X hx
  change dyadic X (blockNorm j H) < ε
  by_contra! h
  have hpow := pow_le_pow_left₀ hε.le h (2 ^ j)
  unfold δ at hsmall hx
  linarith

end Chowla
