module

public import Chowla.Ascent.State
public import Chowla.Sample.Seed
public import Chowla.Sample.Summation

/-! # The two code families supplied by the paired-prime iteration -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} (s : Bins.Supply Q)

abbrev Pre := Label (s.block (h Q))
abbrev Post := Label (s.segment (h Q) (m Q-h Q))
abbrev H (b : Pre s) : ℕ := Q^2 * s.factor 0 (h Q) b
abbrev T (b : Pre s) : ℕ := Q * s.factor 0 (h Q) b
abbrev P (j : Post s) : ℕ := s.factor (h Q) (m Q-h Q) j

abbrev old (A : Finset ℕ) (U V : ℝ) (b : Pre s) (z : ℕ) : ℝ :=
  Divisors.W A U V z * Fixed.L (chosen (s.block (h Q)) b) z

abbrev total (A : Finset ℕ) (U V : ℝ) (j : Post s) (b : Pre s) (z : ℕ) : ℝ :=
  old s A U V b z * Fixed.L (chosen (s.segment (h Q) (m Q-h Q)) j) z

/-- A common pair of dictionaries at the end of the prefix and the
end of the suffix, with error bounds valid for arbitrarily good fits. -/
structure Books (u : Cut) (ε : ℝ) where
  A : Finset ℕ
  U : ℝ
  V : ℝ
  seed : Sample.SeedWeights A U V ε Q
  lower : ∀ b : Pre s, Code (H s b)
  upper : ∀ j : Post s, ∀ b : Pre s, Code (P s j * H s b)
  length : ∀ b, Q^(2^(h Q)) ≤ H s b
  lower_cost : ∀ b, (lower b).cost ≤
    H s b * rho Q (h Q) / B Q (V / Divisors.mass A) (h Q)
  upper_cost : ∀ j b, (upper j b).cost ≤
    ((P s j * H s b : ℕ):ℝ) * rho Q (m Q) / B Q (V / Divisors.mass A) (m Q)
  lower_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ b, prior (s.block (h Q)) b *
      err u (128*T s b) f (old s A U V b) (lower b)) ≤ (e Q ε (h Q))^2 + ξ
  upper_err : ∀ ξ : ℝ, 0 < ξ → ∀ᶠ f in (fits u : Filter Obs),
    (∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
      ∑ b, prior (s.block (h Q)) b * err u (128*(P s j*T s b)) f
        (total s A U V j b) (upper j b)) ≤ (e Q ε (m Q))^2 + ξ

end Chowla.Ascent
