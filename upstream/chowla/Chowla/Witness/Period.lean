module

public import Chowla.Witness.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Choosing the period to absorb the boundary error -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

def padding (s : ℕ) : ℝ := 10 + 2 * cubeLoss s * leakage s

def transferLoss (s : ℕ) : ℝ := 2 * cubeLoss s * (padding s + 1) ^ (s + 1)

theorem padding_ge (s : ℕ) : 10 ≤ padding s := by
  have hc := cubeLoss_pos s
  have he := leakage_nonneg s
  unfold padding
  exact le_add_of_nonneg_right (by positivity)

theorem transferLoss_pos (s : ℕ) : 0 < transferLoss s := by
  have hc := cubeLoss_pos s
  have ha := padding_ge s
  unfold transferLoss
  positivity

/-- Choose the period at a fixed multiple of the word length divided by
    the observed row energy. -/
theorem choose_period (s : ℕ) (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ L : ℕ, 10 * N ≤ L ∧
      2 * cubeLoss s * leakage s * ((N : ℝ) / L) ≤ δ ∧
      δ ≤ (padding s + 1) * ((N : ℝ) / L) := by
  let L := ⌈padding s * N / δ⌉₊
  have ha := padding_ge s
  have h₀ : padding s * N ≤ (L : ℝ) * δ := (div_le_iff₀ hδ).mp (Nat.le_ceil _)
  have hl : 10 * N ≤ L := by
    have hh : 10 * (N : ℝ) ≤ L := calc
      _ ≤ padding s * N := mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _)
      _ ≤ (L : ℝ) * δ := h₀
      _ ≤ L := mul_le_of_le_one_right (Nat.cast_nonneg _) hδ'
    exact_mod_cast hh
  have hL : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨L, hl, ?_, ?_⟩
  · rw [← mul_div_assoc, div_le_iff₀ hL, mul_comm δ]
    exact le_trans (mul_le_mul_of_nonneg_right (by unfold padding; linarith) (Nat.cast_nonneg _)) h₀
  · rw [← mul_div_assoc, le_div_iff₀ hL, mul_comm δ]
    have h₁ : (L : ℝ) < padding s * N / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h₂ : ((L : ℝ) - 1) * δ ≤ padding s * N :=
      (le_div_iff₀ hδ).mp (sub_le_iff_le_add.mpr h₁.le)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

theorem absorb (s : ℕ) {δ u g : ℝ} (hδ : 0 ≤ δ) (hu : 0 ≤ u)
    (hb : 2 * cubeLoss s * leakage s * u ≤ δ) (hc : δ ≤ (padding s + 1) * u)
    (hm : u ^ (s + 1) * δ ≤ cubeLoss s * (g + leakage s * u ^ (s + 2))) :
    δ ^ (s + 2) ≤ transferLoss s * g := by
  have hb' := mul_le_mul_of_nonneg_right hb (pow_nonneg hu (s+1))
  have hm' : u ^ (s + 1) * δ ≤ 2 * cubeLoss s * g := by
    rw [pow_succ _ (s+1)] at hm
    linarith
  have ha := padding_ge s
  calc
    _ = δ ^ (s + 1) * δ := pow_succ _ _
    _ ≤ ((padding s + 1) * u) ^ (s + 1) * δ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ hc _) hδ
    _ = (padding s + 1) ^ (s + 1) * (u ^ (s + 1) * δ) := by rw [mul_pow, mul_assoc]
    _ ≤ (padding s + 1) ^ (s + 1) * (2 * cubeLoss s * g) :=
      mul_le_mul_of_nonneg_left hm' (by positivity)
    _ = _ := by unfold transferLoss; ring

end Chowla.Witness
