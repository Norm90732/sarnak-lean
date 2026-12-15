module

public import Chowla.LocalSieve.Parseval
public import Chowla.Minimax.Exceptions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Simultaneous comparison of all weights on a finite partition

Sum the large sieve bound over the indicators before discarding any
line. The energies of the disjoint cells sum to N. A single exceptional
set then handles every possible choice of bounded weights.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p P N : ℕ}

/-- Indicator of one cell along the fixed trajectory. -/
def indicator (c : ℕ → ι) (j : ι) (n : ℕ) : ℝ := if c n = j then 1 else 0

/-- Total absolute difference between the empirical cell masses. -/
def variation (N : ℕ) (c : ℕ → ι) (b : Fin p) : ℝ :=
  ∑ j, |error N (indicator c j) b|

theorem error_weighted (N : ℕ) (c : ℕ → ι) (b : Fin p) (w : ι → ℝ) (hw : ∀ j, |w j| ≤ 1) :
    |error N (fun n => w (c n)) b| ≤ variation N c b := by
  have he : (fun n => w (c n)) = fun n => ∑ j, indicator c j n * w j := by
    funext n
    simp [indicator,ite_mul]
  rw [he]
  simp only [error, expect_sum_comm, ← expect_mul, ← sum_sub_distrib, ← sub_mul, variation]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hw j))

private theorem indicator_energy (N : ℕ) (c : ℕ → ι) :
    (∑ j, ∑ n ∈ range N, indicator c j n ^ 2) = (N : ℝ) := by
  rw [sum_comm]
  simp [indicator, ite_pow]

private theorem variation_sq (N : ℕ) (c : ℕ → ι) (b : Fin p) :
    variation N c b ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ j, error N (indicator c j) b ^ 2 := by
  simpa only [variation, one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ))
      (fun j => |error N (indicator c j) b|)

private theorem swap_energies (N : ℕ) (c : ℕ → ι) (p : ℕ) :
    (∑ b : Fin p, variation N c b ^ 2) / p ≤
      (Fintype.card ι : ℝ) *
      ∑ j, ((∑ b : Fin p, error N (indicator c j) b ^ 2) / p) := by
  rw [← sum_div, ← mul_div_assoc, sum_comm (s := (univ : Finset ι)), mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum fun b _ => variation_sq N c b)
    (Nat.cast_nonneg _)

/-- Weighted second moment of the entire variation, using the exact
length at each residue. Only one factor of the number of cells is lost. -/
theorem variation_sieve (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι) :
    (N : ℝ) * ∑ p : primes P, ((∑ b : Fin p.val, variation N c b ^ 2) / p.val) ≤
      (Fintype.card ι : ℝ) * (128*(N : ℝ) + 256*(P : ℝ)^2) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hN : (0 : ℝ) < N)
  rw [← mul_assoc, ← sq]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := (univ : Finset ↥(primes P))) fun p _ => swap_energies N c p.val)
      (sq_nonneg (N:ℝ))).trans
  rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => line_sieve hN hPN (indicator c j))
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Fintype.card ι))).trans
  rw [← mul_sum, indicator_energy]
  exact le_of_eq (by ring)

private def over (N : ℕ) (c : ℕ → ι) (τ : ℝ) (p : ℕ) : Finset (Fin p) :=
  univ.filter fun b => τ < variation N c b

private theorem over_le (N : ℕ) (c : ℕ → ι) {τ : ℝ} (hτ : 0 ≤ τ) (p : ℕ) :
    τ^2 * ((over N c τ p).card / (p : ℝ)) ≤
      (∑ b : Fin p, variation N c b ^ 2) / p := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ = ∑ _ ∈ over N c τ p, τ^2 := by rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ b ∈ over N c τ p, variation N c b ^ 2 :=
      sum_le_sum fun b hb => pow_le_pow_left₀ hτ (mem_filter.mp hb).2.le _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

/-- The cost per cell after thresholding at a prescribed total variation. -/
def cost (P N : ℕ) (τ : ℝ) : ℝ :=
  (128*(N : ℝ) + 256*(P : ℝ)^2) / (N * τ^2) / (primes P).card

theorem cell_selection (hN : 0 < N) (hPN : 2*P ≤ N) (c : ℕ → ι)
    {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card ι * cost P N τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → variation N c b ≤ τ := by
  refine ⟨fun p => over N c τ p.val, ?_, fun p b hb =>
    not_lt.mp fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rw [fraction, cost, ← mul_div_assoc, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [le_div_iff₀ (by positivity), mul_comm, mul_assoc, mul_sum (a := τ^2)]
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum fun p _ => over_le N c hτ.le p.val) (Nat.cast_nonneg _)).trans
      (variation_sieve hN hPN c)

/-- A whole list of finite partitions can be handled at once. -/
theorem simultaneous {σ : Type*} [Fintype σ] (hN : 0 < N) (hPN : 2*P ≤ N)
    (c : σ → ℕ → ι) {τ : ℝ} (hτ : 0 < τ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤
      Fintype.card σ * (Fintype.card ι * cost P N τ) ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ a, variation N (c a) b ≤ τ := by
  classical
  let E := fun a => (cell_selection hN hPN (c a) hτ).choose
  refine ⟨Minimax.union E, (fraction_union _ E).trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _a : σ, Fintype.card ι * cost P N τ :=
        sum_le_sum fun a _ => (cell_selection hN hPN (c a) hτ).choose_spec.1
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  · intro p b hb a
    exact (cell_selection hN hPN (c a) hτ).choose_spec.2 p b
      (fun h => hb (mem_biUnion.mpr ⟨a,mem_univ _,h⟩))

end Chowla.LocalSieve
