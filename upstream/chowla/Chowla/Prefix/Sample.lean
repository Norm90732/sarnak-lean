module

public import Chowla.Prefix.Bridge
public import Chowla.Sample.Weights

/-! # Specialization to the initial truncated divisor weights -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

variable {Q P K : ℕ} {A : Finset ℕ} {U V ε δ : ℝ}

/-- Read the exact divisor data supplied by the initial dictionary. -/
def ofWeights (h : Sample.SeedWeights A U V δ Q) : Seed Q :=
  ⟨A, U, V, h.hQ, h.hA, h.hm⟩

theorem ofWeights_loss (h : Sample.SeedWeights A U V δ Q) (u : Cut) :
    I u 1 (fun _ n => (ofWeights h).uncut n - (ofWeights h).weight n) ≤ δ := by
  have he := h.lost u 1
  simp only [Sample.prior_kernel h.hQ h.hA, Nat.cast_one, mul_one] at he
  exact he

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
  (G : Scale s Q P K)

theorem mass_of_weights (h : Sample.SeedWeights A U V δ Q) (u : Cut)
    (hδ : δ ≤ ε) (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) :
    (G.family (ofWeights h)).Mass ε :=
  G.mass _ ((ofWeights_loss h u).trans hδ) hbudget

theorem weight_bound (h : Sample.SeedWeights A U V δ Q) (a : Label s) (n : ℕ) :
    (G.family (ofWeights h)).W a n ≤ V / Divisors.mass A * (Fixed.cap (chosen s a))^2 :=
  mul_le_mul (h.bound n) (Fixed.L_le _ n) (Fixed.L_nonneg _ n) ((h.nonneg n).trans (h.bound n))

theorem weight_cap (h : Sample.SeedWeights A U V δ Q) {R : ℝ}
    (hR : ∀ a, Sample.cap₀ Q * (Fixed.cap (chosen s a))^2 ≤ R)
    (a : Label s) (n : ℕ) : (G.family (ofWeights h)).W a n ≤ R :=
  (G.weight_bound h a n).trans ((mul_le_mul_of_nonneg_right h.capHi (sq_nonneg _)).trans (hR a))

end Scale

end Chowla.Prefix
