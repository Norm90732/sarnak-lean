module

public import Chowla.Rows.Pooling
public import Chowla.Prefix.Words
public import Chowla.Ascent.Interface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pool the error of the actual record prices over the two sets of labels -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open StageBins (Label chosen prior)
open Chowla.Sample.Schedule

variable {r E₀ E₁ ξ : ℝ}

private theorem linear_avg {α : Type*} [Fintype α] (w : α → ℝ) (hw : ∑ i, w i = 1)
    (X Y : α → ℝ) (ξ : ℝ) :
    (∑ i, w i * (250000 * (128 * X i + 128 * Y i + ξ))) =
      250000 * (128 * (∑ i, w i * X i) + 128 * (∑ i, w i * Y i) + ξ) := by
  simp only [mul_left_comm (w _) (250000:ℝ), ← mul_sum, mul_add,
    sum_add_distrib, mul_left_comm (w _) (128:ℝ), ← sum_mul, hw, one_mul]

theorem pool_numbers {α β : Type*} [Fintype α] [Fintype β]
    (w : α → ℝ) (v : β → ℝ) (hw : ∑ i, w i = 1) (hv : ∑ i, v i = 1)
    (hw₀ : ∀ i, 0 ≤ w i)
    (X Y : α → β → ℝ) (A : α → ℝ) (ξ : ℝ)
    (hx : ∀ i, (∑ j, v j * X i j) ≤ 4 * A i + 12 * r)
    (h₀ : (∑ i, w i * A i) ≤ E₀)
    (h₁ : (∑ j, v j * ∑ i, w i * Y i j) ≤ E₁) :
    (∑ j, v j * ∑ i, w i * (250000 * (128 * X i j + 128 * Y i j + ξ))) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) := by
  have hX : (∑ i, w i * ∑ j, v j * X i j) ≤ 4 * E₀ + 12 * r := by
    refine le_trans (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw₀ i))) ?_
    simp only [mul_add, sum_add_distrib, ← sum_mul, hw, one_mul, mul_left_comm (w _) (4:ℝ),
      ← mul_sum]
    linarith only [h₀]
  have he : (∑ j, v j * ∑ i, w i * X i j) = ∑ i, w i * ∑ j, v j * X i j := by
    simp only [mul_sum, mul_left_comm (v _) (w _)]
    exact sum_comm
  have ha (j) := linear_avg w hw (fun i => X i j) (fun i => Y i j) ξ
  simp_rw [ha]
  rw [linear_avg _ hv, he]
  linarith only [hX, h₁]

/-- The two errors that the ascent actually supplies can be pooled
before the common suffix is selected. -/
theorem pooled_prices {Q : ℕ} {u : Cut} {ε : ℝ}
    {s : Bins.Supply Q} (books : Ascent.Books s u ε) (Y : Obs) (ξ : ℝ)
    (hx : ∀ b, (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      Ascent.err u (128*Ascent.T s b) Y
        (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
          (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b)) ≤
        4 * Ascent.err u (128*Ascent.T s b) Y
          (Ascent.old s books.A books.U books.V b) (books.lower b) + 12*r)
    (h₀ : (∑ b, prior (s.block (h Q)) b *
      Ascent.err u (128*Ascent.T s b) Y
        (Ascent.old s books.A books.U books.V b) (books.lower b)) ≤ E₀)
    (h₁ : (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
        (Ascent.total s books.A books.U books.V j b) (books.upper j b)) ≤ E₁) :
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * Prefix.Row.price u (Ascent.T s b) (Ascent.P s j)
        (chosen (s.segment (h Q) (m Q-h Q)) j) (Ascent.old s books.A books.U books.V b)
        (books.lower b) (books.upper j b) ξ Y) ≤
      250000 * (128 * (4*E₀ + 12*r) + 128 * E₁ + ξ) :=
  pool_numbers (prior (s.block (h Q))) (prior (s.segment (h Q) (m Q-h Q)))
    (StageBins.prior_sum _) (StageBins.prior_sum _) (StageBins.prior_nonneg _)
    (fun b j => Ascent.err u (128*Ascent.T s b) Y
      (lowerW (chosen (s.segment (h Q) (m Q-h Q)) j)
        (Ascent.old s books.A books.U books.V b) (Ascent.P s j)) (books.lower b))
    (fun b j => Ascent.err u (128*(Ascent.P s j*Ascent.T s b)) Y
      (Ascent.total s books.A books.U books.V j b) (books.upper j b))
    (fun b => Ascent.err u (128*Ascent.T s b) Y
      (Ascent.old s books.A books.U books.V b) (books.lower b)) ξ hx h₀ h₁

end Chowla.Rows
