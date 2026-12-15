module

public import Chowla.MarkedArithmetic.Moments
public import Chowla.MarkedArithmetic.Bands
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Positive initial segments of powers of the mark

The zero-shift system of congruences always contains zero. Including it
first, then subtracting it for each tuple, pays for the unit error in
the congruence count. No relation between the length of the interval
and the product of the prime band endpoints is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : ι → Finset ℕ} {P U H N : ℝ}

omit [DecidableEq ι] [DecidableEq κ] in
private theorem event_positive (h : Data A P U H N)
    (w : Tuple (rows κ A)) (n : ℕ) :
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) (fun _ => 0) (1+t) ≤
      ((n:ℝ)+1)*cost ∅ (primes w) := by
  have hsol (x : ℤ) (_ : ∀ k, (row ((flatten κ A).symm w) k:ℤ) ∣ x+(0:ℤ)) :
      (rad (primes (flatten κ A ((flatten κ A).symm w))):ℝ)⁻¹ ≤ cost ∅ (primes w) := by
    rw [Equiv.apply_symm_apply]
    exact cost_bound _ _ fun p hp => ((h.matrix κ).mem _ hp).1
  have hu := h.event_upper ((flatten κ A).symm w) (fun _ => 0) 0 (n+1)
    (cost_nonneg ∅ (primes w)) hsol
  rw [sum_range_succ'] at hu
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_add] at hu
  have h0 : event (row ((flatten κ A).symm w)) (fun _ => 0) 0 = 1 :=
    event_yes (fun _ => dvd_zero _)
  rw [h0,add_comm (1:ℝ)] at hu
  simpa only [add_comm (1:ℤ)] using (le_of_add_le_add_right hu)

theorem moment_positive (h : Data A P U H N) (n : ℕ) :
    moment A (fun _ : κ => 0) 1 n ≤
      ((n:ℝ)+1)*(H*(U+Fintype.card (κ × ι)))^Fintype.card (κ × ι) := by
  have hm := h.matrix κ
  have hh := zero_le_one.trans h.hpos
  have hu := h.upos
  have he : raw A (fun _ : κ => 0) 1 n ≤ ((n:ℝ)+1) *
      (U+Fintype.card (κ × ι))^Fintype.card (κ × ι) := by
    refine (sum_le_sum (s := univ) (fun w _ => event_positive (κ := κ) h w n)).trans ?_
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [card_empty,Nat.cast_zero,add_zero] using
      sum_cost ∅ (rows κ A) h.upos hm.massLe
  rw [moment_eq]
  apply (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hm.combined_pos.le)).trans
  refine (mul_le_mul_of_nonneg_right hm.combined_inv_le (by positivity :
    0 ≤ ((n:ℝ)+1)*(U+Fintype.card (κ × ι))^Fintype.card (κ × ι))).trans_eq ?_
  rw [mul_pow]
  ring

omit [Fintype κ] [DecidableEq κ] in
theorem second_segment (h : Data A P U H N) (n : ℕ) :
    ∑ m ∈ Icc 1 n, ρ A (m:ℤ)^2 ≤
      ((n:ℝ)+1)*((H*(U+2*Fintype.card ι))^Fintype.card ι)^2 := by
  have hu := moment_positive (κ := Fin 2) h n
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [moment,add_zero,prod_const,card_univ,Fintype.card_fin,
    Fintype.card_prod,Nat.cast_mul,Nat.cast_ofNat] at hu
  rw [← pow_mul, Nat.mul_comm _ 2]
  simpa only [Nat.cast_add,Nat.cast_one] using hu

end Chowla.PeriodicTwists
