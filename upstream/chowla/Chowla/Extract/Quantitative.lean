module

public import Chowla.Extract.Prime
public import Chowla.Sieve.Quantitative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dyadic calibration of the extraction costs

For energy greater than twice 2⁻ᵘ, the cube length may be chosen
of order 2ᵘ. If H/J is at most 2ᵛ, the sieve depth is linear in u+v+1.
The required log prime scale is quadratic in u+v+1. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {P J H R s K u v : ℕ} {B : ℤ → ℂ}

/-- The combinatorial constant in the fraction of repeated vertices. -/
def diagonalCost (s : ℕ) : ℕ := (2^s * (2^s*s)) * (s+1)^(s+1)

theorem diagonals_small (hk : diagonalCost s * 2^u < K) :
    ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < (2⁻¹:ℝ)^u := by
  have hK := Nat.zero_lt_of_lt hk
  have hp := card_cube_pos s hK
  have hm : (diagonals s K).card * K ≤ diagonalCost s * Nat.card (Reverse.Cube s K) := by
    calc
      _ ≤ 2^s * (2^s*s) * K^s * K := Nat.mul_le_mul_right K (card_diagonals_le s K)
      _ = 2^s * (2^s*s) * K^(s+1) := by rw [pow_succ, Nat.mul_assoc]
      _ ≤ 2^s * (2^s*s) * ((s+1)^(s+1) * Nat.card (Reverse.Cube s K)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hK)
      _ = _ := (Nat.mul_assoc _ _ _).symm
  calc
    _ ≤ (diagonalCost s : ℝ) / K := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact_mod_cast hm
    _ < _ := by
      rw [inv_pow, ← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      exact_mod_cast hk

def precision (u v : ℕ) := 2*u + v + 18

lemma precision_le (u v : ℕ) :
    (2⁻¹:ℝ)^precision u v ≤ ((2⁻¹:ℝ)^u)^2 / (2 * patternCost ((2:ℝ)^v+1)) := by
  have hv := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := v)
  have hc : 2 * patternCost ((2:ℝ)^v+1) ≤ 2^v * 2^18 := by
    unfold patternCost sampleCost
    linarith only [hv]
  have hh := patternCost_pos (show 0 < (2:ℝ)^v+1 by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc
    _ ≤ (2⁻¹:ℝ)^precision u v * (2^v * 2^18) :=
      mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by
      rw [precision, mul_comm 2 u, pow_add, pow_add, pow_mul]
      simp only [inv_pow]
      field_simp

/-- With u and v allowed to grow independently, the precision is
linear and the normalization loss is polynomial in the sieve depth. -/
theorem calibrated_rows (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u v R K P J H : ℕ} {B : ℤ → ℂ},
      diagonalCost s * 2^u < K → C * (precision u v + 1) ≤ R →
      threshold (2^s) R ≤ P → 200^4 ≤ P → 200^4 ≤ J → 2*K*J ≤ H →
      (H:ℝ) ≤ 2^v * (J:ℝ) → Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      2*(2⁻¹:ℝ)^u ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
      ((2⁻¹:ℝ)^precision u v / loss (2^s) R) ^ (2^(2^s)) <
        rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨C,hC,he⟩ := calibrate_loss (by positivity : 0 < (2:ℕ)^s)
  refine ⟨C,hC,?_⟩
  intro u v R K P J H B hK hCR hP hp hj hH hA hsup hB hlarge
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hCR
  have hl := loss_pos (2^s) hR
  have h := band_rows_lower hs (Nat.zero_lt_of_lt hK) hR hP hp hj hH (by positivity)
    hA hsup hB (by positivity : 0 < (2⁻¹:ℝ)^u)
    (fun hq => (he _ _ hCR hP hq 0 _).trans (precision_le u v))
    (diagonals_small hK) hlarge
  exact lt_of_le_of_lt (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right (precision_le u v) hl.le) _) h

end Chowla.Extract
