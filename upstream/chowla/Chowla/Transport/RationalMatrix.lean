module

public import Chowla.Transport.Matrix
public import OAI.Combinatorics.Progressions.Linear.RationalMatrixSeparation
public import OAI.Combinatorics.Progressions.Sampling.RationalSpanGrid

/-! # Coefficient and denominator growth under rectangular rational matrices -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {ι κ : Type*} {x : ι → ℝ} {y : κ → ℝ} {q d H : ℕ}

lemma grid_iff : x ∈ realDenominatorGrid q ↔ OnGrid q x := by
  constructor
  · rintro ⟨a, ha⟩ i
    exact ⟨a i, congrFun ha i⟩
  · intro h
    choose a ha using h
    exact ⟨a, funext ha⟩

lemma array_whole [Fintype ι] (a : ι → ℚ) (i : ι) :
    Whole ((arrayDenominator a : ℝ) * (a i : ℝ)) := by
  classical
  refine ⟨clearedArray a i, ?_⟩
  exact_mod_cast (clearedArray_cast a i)

def coordSmooth (d H : ℕ) (E : ℝ) := (d:ℝ)*H*E

def coordGrid (d H q : ℕ) := H^(d*d)*q

section
variable [Fintype ι] (m : ι → κ → ℚ)
    (hm : ∀ i j, RationalHeightLE (m i j) H)
    (hr : ∀ j, y j = ∑ i, x i * (m i j : ℝ))
    (hd : Fintype.card ι ≤ d)

include hm hr hd in
theorem matrix_smooth {k : ℕ} {N E : ℝ} (hN : 0 ≤ N) (hE : 0 ≤ E)
    (hx : Smooth (fun _ => k) N E x) :
    Smooth (fun _ => k) N (coordSmooth d H E) y := by
  intro j
  rw [hr]
  calc
    _ ≤ (∑ i, |x i * (m i j : ℝ)|) * N^k :=
      mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (pow_nonneg hN _)
    _ ≤ ∑ _ : ι, (H:ℝ) * E := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul, mul_comm |x i|, mul_assoc]
      exact mul_le_mul (hm i j).abs_real_le (hx i)
        (mul_nonneg (abs_nonneg _) (pow_nonneg hN _)) (Nat.cast_nonneg _)
    _ = coordSmooth (Fintype.card ι) H E := by simp [coordSmooth, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) (Nat.cast_nonneg _)) hE

include hm hr hd in
theorem matrix_grid [Fintype κ] (hd' : Fintype.card κ ≤ d) (hH : 1 ≤ H)
    (hq : 0 < q) (hx : OnGrid q x) :
    ∃ r, 0 < r ∧ r ≤ coordGrid d H q ∧ OnGrid r y := by
  let a : ι × κ → ℚ := fun ij => m ij.1 ij.2
  refine ⟨arrayDenominator a * q, Nat.mul_pos (arrayDenominator_pos _) hq, ?_, ?_⟩
  · apply Nat.mul_le_mul_right
    apply (arrayDenominator_le a (H := H) (fun ij => (hm ij.1 ij.2).2)).trans
    rw [Fintype.card_prod]
    exact Nat.pow_le_pow_right hH (Nat.mul_le_mul hd hd')
  · intro j
    rw [hr, Finset.mul_sum, Nat.cast_mul]
    apply Whole.sum
    intro i _
    convert (hx i).mul (array_whole a (i,j)) using 1
    dsimp only [a]
    ring

end
end Chowla.Transport
