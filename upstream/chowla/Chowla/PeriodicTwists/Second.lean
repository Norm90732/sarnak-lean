module

public import Chowla.PeriodicTwists.Moments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Second moments for the Mellin windows -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset

namespace Chowla.PeriodicTwists
open MarkedArithmetic Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : ι → Finset ℕ} {P H N c X U : ℝ}

theorem second_window (h : Data A P 2 H N) (hX : 1 ≤ X) (hc : 0 ≤ c) (hc8 : c ≤ 8)
    (hU : 3*(H*(2+2*Fintype.card ι))^Fintype.card ι ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊c*X⌋₊, ρ A (n:ℤ)^2 ≤ X*U^2 := by
  have hx := zero_lt_one.trans_le hX
  have hh := zero_lt_one.trans_le h.hpos
  have h1 : 1 ≤ ⌈X / 4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have h2 : (⌊c*X⌋₊:ℝ)+1 ≤ 9*X := by
    linarith [Nat.floor_le (mul_nonneg hc hx.le), mul_le_mul_of_nonneg_right hc8 hx.le]
  have hs : Icc ⌈X / 4⌉₊ ⌊c*X⌋₊ ⊆ Icc 1 ⌊c*X⌋₊ :=
    fun _ h => mem_Icc.mpr ⟨h1.trans (mem_Icc.mp h).1, (mem_Icc.mp h).2⟩
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  refine (second_segment h _).trans ((mul_le_mul_of_nonneg_right h2 (sq_nonneg _)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU 2) hx.le)
  apply le_of_eq
  ring

variable {S T : Finset ℕ} {Y Z : ℝ} {j : ℕ}

theorem second_nu (hS : BandBounds S P Y H) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*(j:ℝ)))^j ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊4*X⌋₊, Band.ν S j n ^ 2 ≤ X*U^2 := by
  have hu := second_window (hS.repeat j) hX (c := 4) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_fin] using hU)
  simpa only [ρ_repeat] using hu

theorem second_joint (hS : BandBounds S P Y H) (hT : BandBounds T P Z H)
    (hd : Disjoint S T) (hYZ : Y ≤ Z) (hX : 1 ≤ X)
    (hU : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    ∑ n ∈ Icc ⌈X / 4⌉₊ ⌊8*X⌋₊, (Band.ν S j n * Band.mark T n)^2 ≤ X*U^2 := by
  have hu := second_window (hS.pair hT hYZ j 1) hX (c := 8) (by norm_num) (by norm_num)
    (U := U) (by simpa only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Nat.cast_one] using hU)
  simpa only [ρ_joint hS.prime hT.prime hd] using hu

end Chowla.PeriodicTwists
