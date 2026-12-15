module

public import Chowla.Direct.Periodic
public import Chowla.Direct.Truncation

/-! # A detector with periodic weights and high moments

This variant is useful when the tested sequence is an unbounded
sieve weight. The cap, moment, and tolerance may all vary with the
length. The detector exponent is independent of these parameters.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

/-- Take a periodic and interval cut of the test, and truncate the input
using one higher moment. This result also applies when the period is
longer than the interval. -/
theorem exists_weighted_cut_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (M : ℕ) [NeZero M] (a b : ℕ), a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      A * Real.exp (-((p + C) ^ C + B)) ≤
        finiteSupportGowersNorm (d + 1) (Finset.Ico 0 (M : ℤ)) v + 2 * ε := by
  obtain ⟨C, hC, hdet⟩ := exists_periodic_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB M _ a b hab hb v A ε k hA hε hm hc
  refine detector_of_moment d _ v hA hε ?_ hm hc (hdet p hp u hu q w B hw hB M a b hab hb)
  intro x _
  rw [norm_mul, norm_mul]
  apply (mul_le_of_le_one_right (by positivity) (hw _)).trans
  exact (mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hunit x)

end Chowla.Direct
