module

public import Chowla.Sieve.FiniteRecurrence
public import Chowla.Sieve.Accuracy
public import OAI.Combinatorics.Progressions.Polynomial.WeylStepScales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One polynomial bounding all recurrence costs -/

@[expose] public section
noncomputable section
open Finset Filter OAI.Erdos3 Polynomial
open scoped BigOperators

namespace Chowla.Sieve

def recurrencePolynomial (j : ℕ) : Polynomial ℕ :=
  let D : Polynomial ℕ := X^12
  let A := (weylBudgetPolynomial (j-1)).comp (C 32 * D)
  let B := C 32 * D * A
  let F := D * (C 2 * (C (2^j) * B + 1) + 1)
  let L := C 26 * (X + 1) * C (2^(j+1)) + 1
  C (200^4) + X * L + (A + C 512 * D + B + C 4 * F + C 8 * F * B)

theorem recurrencePolynomial_eval (j T : ℕ) :
    (recurrencePolynomial j).eval T =
      200^4 + T * level (j+1) T +
      recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) := by
  simp only [recurrencePolynomial, recurrenceCost, level, slots, eval_add, eval_mul, eval_pow,
    eval_C, eval_X, eval_one, eval_comp, weylBudgetPolynomial_eval]

theorem eventual_recurrence_cost (j : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop,
      200^4 + T * level (j+1) T +
        recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by
  let B := recurrencePolynomial j
  refine ⟨B.natDegree+1, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (B.eval 1)] with T ht hb
  rw [← recurrencePolynomial_eval, pow_succ, mul_comm _ T]
  exact (natPolynomial_eval_le_one_mul_pow B ht).trans (Nat.mul_le_mul_right _ hb)

/-- Arbitrary inverse Weyl bounds with this cost suffice. -/
theorem recurrence_of_monomial (j : ℕ) (hj : 0 < j)
    (hweyl : ∀ {P D : ℕ}, 0 < D → 0 < P → weylBudget (j-1) (32*D) ≤ P →
      MonomialBound j P D (weylBudget (j-1) (32*D))) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ T : ℕ in atTop, ∀ P : ℕ,
      2^(T^d) ≤ P → Recurs j P T (T^d) := by
  obtain ⟨d, hd, hcost⟩ := eventual_recurrence_cost j
  refine ⟨d, hd, ?_⟩
  filter_upwards [eventually_gt_atTop 0, hcost, eventual_accuracy j d,
    eventual_mass_cost (j+1)] with T ht hc ha hm
  intro P hp
  have hu : T^d ≤ P := Nat.lt_two_pow_self.le.trans hp
  have hc' : recurrenceCost j (T^12) (weylBudget (j-1) (32*T^12)) ≤ T^d := by omega
  have hbudget : weylBudget (j-1) (32*T^12) ≤ P := by
    unfold recurrenceCost at hc'
    dsimp only at hc'
    omega
  have hthr : threshold (j+1) T ≤ P :=
    (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show T * level (j+1) T ≤ T^d by omega)).trans hp
  exact sieve_recurs hj ht (by positivity : 0 < T^12) hthr (by omega) hu hc' hm
    (ha hthr) (hweyl (by positivity) (by omega) hbudget)

end Chowla.Sieve
