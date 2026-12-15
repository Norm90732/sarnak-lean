module

public import Chowla.Prefix.Weights
public import Chowla.Divisors.Period
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # The prior of the initial divisor

The full initial count is exactly the mixture of divisibility marks with
probabilities proportional to the reciprocal divisor. The mass deficit in
the ordinary initial estimate transfers to any common multiple of its period.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Divisors

/-- The initial divisor data from the first dictionary construction. -/
structure Seed (Q : ℕ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  pos : 0 < Q
  window : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q
  positive : 0 < mass A

namespace Seed

variable {Q : ℕ} (S : Seed Q)

abbrev Letter := ↥S.A
def prior (d : S.Letter) : ℝ := (d.val : ℝ)⁻¹ / mass S.A
def weight (n : ℕ) : ℝ := W S.A S.U S.V n
def uncut (n : ℕ) : ℝ := w S.A n / mass S.A

theorem d_pos (d : S.Letter) : 0 < d.val := S.pos.trans_le (S.window _ d.property).1

theorem d_dvd (d : S.Letter) : d.val ∣ (2*Q).factorial :=
  Nat.dvd_factorial (S.d_pos d) (S.window _ d.property).2.le

theorem prior_nonneg (d : S.Letter) : 0 ≤ S.prior d :=
  div_nonneg (by positivity) S.positive.le

theorem prior_sum : ∑ d, S.prior d = 1 := by
  unfold prior
  rw [← sum_div, sum_coe_sort S.A (fun d => (d:ℝ)⁻¹)]
  exact div_self S.positive.ne'

theorem weight_period : Haar.Depends (2*Q).factorial S.weight :=
  fun _ _ h => W_modEq S.pos S.window S.U S.V h

theorem uncut_period : Haar.Depends (2*Q).factorial S.uncut :=
  fun _ _ h => congrArg (· / mass S.A) (w_modEq S.pos S.window h)

theorem weight_nonneg (n : ℕ) : 0 ≤ S.weight n := W_nonneg _ _ _ _

theorem weight_le (n : ℕ) : S.weight n ≤ S.uncut n := W_le _ _ _ _

theorem weight_mul {d : ℕ} (hd : d.Coprime (2*Q).factorial) (n : ℕ) :
    S.weight (d*n) = S.weight n := W_coprime S.pos S.window S.U S.V hd n

theorem uncut_eq (n : ℕ) :
    S.uncut n = ∑ d : S.Letter, S.prior d * Erase.mark d.val n := by
  rw [uncut, w_nat, ← sum_coe_sort S.A (fun d => if d ∣ n then (1:ℝ) else 0), sum_div]
  refine sum_congr rfl fun d _ => ?_
  have hd := S.d_pos d
  have hm := S.positive
  by_cases h : d.val ∣ n
  · simp only [prior, Erase.mark, ite_eq_left h]
    field_simp
  · simp [prior, Erase.mark, h]

variable {M : ℕ} [NeZero M]

theorem uncut_mean (hd : (2*Q).factorial ∣ M) : Haar.mean M S.uncut = 1 := by
  have he (d : S.Letter) := Haar.mean_mark M ((S.d_dvd d).trans hd)
  rw [show S.uncut = (fun n => ∑ d : S.Letter, S.prior d * Erase.mark d.val n)
    from funext S.uncut_eq, Haar.mean_sum M _ (fun d n => S.prior d * Erase.mark d.val n)]
  simp only [Haar.mean_const_mul, he, mul_one, S.prior_sum]

/-- Only the initial loss estimate on the unit grid is needed. -/
theorem weight_mass {u : Cut} {ε : ℝ} (hd : (2*Q).factorial ∣ M)
    (hloss : I u 1 (fun _ n => S.uncut n - S.weight n) ≤ ε) :
    1 - ε ≤ Haar.mean M S.weight := by
  have hp : Haar.Depends M (fun n => S.uncut n - S.weight n) := fun x y h =>
    congrArg₂ (· - ·) (S.uncut_period.of_dvd hd x y h) (S.weight_period.of_dvd hd x y h)
  rw [Haar.I_eq_mean u 1 M hp, Nat.cast_one, one_mul, Haar.mean_sub, S.uncut_mean hd] at hloss
  linarith only [hloss]

end Seed

end Chowla.Prefix
