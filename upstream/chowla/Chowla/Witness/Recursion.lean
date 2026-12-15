module

public import Chowla.Witness.Cyclic
public import Chowla.Witness.Split
public import Chowla.Join.Measure

/-! # Two recursions for the local powers

The exact row expression and the box with sampled steps agree at order
zero. At higher orders their recursions differ only by the step weights
on the central window.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Join

namespace Chowla.Witness

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

def rowPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  (p : ℝ) ^ s * ∑ a ∈ Finset.range p, (gowersMoment s (placed L (strand p a f))).re

def gridPower (s L : ℕ) [NeZero L] (p : ℕ) (f : ℤ → ℂ) : ℝ :=
  box (List.replicate s (grid L p)) (placed L f)

theorem power_zero (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    gridPower 0 L p f = rowPower 0 L p f := by
  rw [gridPower, rowPower, List.replicate_zero, box_nil, pow_zero, one_mul,
    ← placed_zero_moment hf hL hp, gowersMoment, expect_re]

theorem rowPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) (s : ℕ) :
    rowPower (s + 1) L p f = ∑ h ∈ short L N, ideal L p h *
      rowPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  simp only [ideal, ite_mul, zero_mul]
  rw [← Finset.sum_filter, sum_short_multiples hL hp (fun t =>
    (p : ℝ) / L * rowPower s L p (multiplicativeDerivative f t))]
  unfold rowPower
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := scaled L N p)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [strand_moment_succ hf hL (Finset.mem_range.mp ha), ← Finset.mul_sum, ← Finset.mul_sum, pow_succ]
  ring

theorem box_zero {G : Type*} [AddCommGroup G] [Fintype G] (A : List (Dir G)) :
    box A (fun _ => 0) = 0 := by
  induction A with
  | nil => simp
  | cons Q A ih =>
    rw [box_cons]
    simp [derivative_zero, ih]

theorem gridPower_succ (hf : Supported N f) (hL : 10 * N ≤ L) (p s : ℕ) :
    gridPower (s + 1) L p f = ∑ h ∈ short L N, mu L p h *
      gridPower s L p (multiplicativeDerivative f h.valMinAbs) := by
  let A := List.replicate s (grid L p)
  let F := fun h => box A (multiplicativeDerivative (placed L f) h)
  unfold gridPower
  rw [List.replicate_succ, box_cons, pairs, Finset.expect_product]
  change (𝔼 a ∈ multiples L p, 𝔼 b ∈ multiples L p, F (b - a)) = _
  rw [mu_expect]
  have hzero (h : ZMod L) (_ : h ∈ Finset.univ) (hh : h ∉ short L N) :
      mu L p h * F h = 0 := by
    have hn : ¬ |h.valMinAbs| < (N : ℤ) := by simpa [short] using hh
    unfold F
    rw [placed_diff_zero hf hL hn, box_zero, mul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ (short L N)) hzero]
  apply Finset.sum_congr rfl
  intro h hh
  unfold F
  rw [placed_derivative hf hL (Finset.mem_filter.mp hh).2]

end Chowla.Witness
