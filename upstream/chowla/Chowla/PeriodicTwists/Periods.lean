module

public import Chowla.PeriodicTwists.Classes
public import Mathlib.Data.Nat.Periodic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing over the possible periods and residues

The selected period and even the multiplier may depend arbitrarily on
the individual interval. All choices are dominated by a single finite
sum of absolute values of residue class sums. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {K R : ℝ} {q : ℕ} {ψ : ℕ → ℂ} {f : ℕ → ℂ}

theorem periodic_sum (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) :
    (∑ n ∈ D, f n * ψ n) = ∑ a ∈ range q, residueSum D q a f * ψ a := by
  simp only [residueSum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun n _ => ?_
  have ha (a : ℕ) (h : a ∈ range q) : a ≡ n [MOD q] ↔ n % q = a := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp h),eq_comm]
  symm
  calc
    _ = ∑ a ∈ range q, if n % q = a then f n * ψ a else 0 := by
      refine sum_congr rfl fun a h => ?_
      simp only [ha _ h]
    _ = _ := by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)), hψ.map_mod_nat]

theorem periodic_sum_le (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) (hb : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ D, f n * ψ n‖ ≤ ∑ a ∈ range q, ‖residueSum D q a f‖ := by
  rw [periodic_sum D f hq hψ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb a)

theorem aggregate_periods (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hclass : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ K → ∀ a : ℕ,
      ∑ i ∈ A, ‖residueSum (B i) q a f‖ ≤ R)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, f n * ψ i n‖ ≤ R*K^2 := by
  let M := ⌊K⌋₊
  let J := Icc 1 M
  let F (i : ι) (q a : ℕ) := ‖residueSum (B i) q a f‖
  have hj (i : ι) (hi : i ∈ A) : q i ∈ J :=
    mem_Icc.mpr ⟨(hq i hi).1, Nat.le_floor (hq i hi).2⟩
  calc
    _ ≤ ∑ i ∈ A, ∑ r ∈ J, ∑ a ∈ range M, F i r a := by
      refine sum_le_sum fun i hi => ?_
      refine (periodic_sum_le _ _ (hq i hi).1 (hψ i hi) (hb i hi)).trans ?_
      have hn (r a : ℕ) : 0 ≤ F i r a := norm_nonneg _
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Icc.mp (hj i hi)).2)
        (fun a _ _ => hn (q i) a)).trans (single_le_sum
          (fun r _ => sum_nonneg fun a _ => hn r a) (hj i hi))
    _ ≤ ∑ _r ∈ J, ∑ _a ∈ range M, R := by
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => hclass r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hK)) a
    _ = R * (M:ℝ)^2 := by
      have hc : J.card = M := by rw [show J = Icc 1 M from rfl,Nat.card_Icc]; omega
      rw [sum_const,sum_const,hc,card_range,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hK) _) hR

end Chowla.PeriodicTwists
