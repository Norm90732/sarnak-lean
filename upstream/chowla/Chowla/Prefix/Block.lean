module

public import Chowla.Prefix.Scale
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Multiplying the rounded stage lengths

The time parameter is built out of the integer parts of the individual
stages. Rounding is taken before multiplying across stages. The same
calculation applies to a prefix or a suffix of any number of stages.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

namespace Block

variable {r k Q P K : ℕ}

/-- The product of the rounded stage multipliers. -/
def step (b : Fin r × Fin k → Bin) : ℕ :=
  ∏ j : Fin r, ⌊Fixed.X (fun i => b (j,i))⌋₊

theorem step_pos (b : Fin r × Fin k → Bin) : 0 < step b := by
  refine prod_pos fun j _ => Nat.floor_pos.mpr ?_
  exact one_le_prod₀ fun i _ => (b (j,i)).hx

theorem step_le_X (b : Fin r × Fin k → Bin) : (step b : ℝ) ≤ Fixed.X b := by
  rw [step, Nat.cast_prod, Fixed.X, Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
    Nat.floor_le (Fixed.X_pos (fun i => b (j,i))).le

theorem d_eq (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) :
    Fixed.d b c = ∏ j, Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) :=
  Fintype.prod_prod_type (fun a => (c a).val)

theorem step_le_d (b : Fin r × Fin k → Bin) (c : Fixed.Choice b) : step b ≤ Fixed.d b c :=
  Nat.cast_le (α := ℝ) |>.mp ((step_le_X b).trans (Fixed.X_le b c))

theorem d_le_step {L : ℝ} (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    (Fixed.d b c : ℝ) ≤ L^r * (step b : ℝ) := by
  rw [d_eq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j _ => h j)).trans_eq ?_
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, step, Nat.cast_prod]

theorem budget_le {v : ℝ} (s : Fin r × Fin k → Slot)
    (hv : 0 < v) (h : ∀ i, v ≤ (s i).V) :
    StageBins.budget s ≤ 8 * r * k / v := by
  refine (sum_le_sum (s := univ) (fun i _ =>
    div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 8) hv (h i))).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul]
  ring

theorem step_upper {L : ℝ} (hL : L^r ≤ 3/2) (Q : ℕ)
    (b : Fin r × Fin k → Bin) (c : Fixed.Choice b)
    (h : ∀ j : Fin r, (Fixed.d (fun i => b (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => b (j,i))⌋₊) :
    2*Q * Fixed.d b c ≤ 3 * (Q * step b) := by
  have hd := (d_le_step b c h).trans
    (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (step b)))
  have he : 2*(Q : ℝ) * Fixed.d b c ≤ 3 * (Q * (step b : ℝ)) := by
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg Q : (0:ℝ) ≤ Q)]
  exact_mod_cast he

theorem length_le {y z : ℝ} (b : Fin r × Fin k → Bin)
    (hQ : (Q:ℝ)^2 ≤ y) (hX : y * Fixed.X b ≤ z) :
    Q^2 * step b ≤ ⌊z⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_pow]
  exact (mul_le_mul hQ (step_le_X b) (Nat.cast_nonneg _) ((sq_nonneg _).trans hQ)).trans hX

/-- The prefix scale with sharp integer stage lengths. -/
def scale (s : Fin r × Fin k → Slot) {L : ℝ} (hL : L^r ≤ 3/2)
    (hs : StageBins.Separate s) (hQ : 2 ≤ Q)
    (hl : ∀ p ∈ StageBins.S s, 2*Q < p) (ht : 3*K < P)
    (hH : ∀ a, Q^2 * step (chosen s a) ≤ K)
    (h : ∀ (a : Label s) (c : Fixed.Choice (chosen s a)) (j : Fin r),
      (Fixed.d (fun i => chosen s a (j,i)) (fun i => c (j,i)) : ℝ) ≤
      L * ⌊Fixed.X (fun i => chosen s a (j,i))⌋₊) : Scale s Q P K where
  H a := Q^2 * step (chosen s a)
  T a := Q * step (chosen s a)
  separate := hs
  start := hQ
  lower := hl
  top := ht
  time_pos a := Nat.mul_pos (by omega) (step_pos _)
  time_le a := Nat.mul_le_mul_right _ (by rw [sq]; exact Nat.le_mul_self _)
  length := hH
  lo a c := Nat.mul_le_mul_left Q (step_le_d _ c)
  hi a c := step_upper hL Q _ c (h a c)

end Block

end Chowla.Prefix
