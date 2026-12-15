module

public import Chowla.Sieve.Ordinary
public import Chowla.Sieve.Windows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # The unmarked sample is uniformly small on a uniform starting word

Fix a set of shifts containing zero. Quantifiers over the field, the
prime weights, X and n occur after the word threshold has been chosen.
The only remaining input on the primes is the dyadic lower bound. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Filter
open scoped BigOperators Topology

namespace Chowla.Sieve
open Chowla.Law

def normalization (s : Finset ℕ) (K : ℝ) : ℝ := max K 1 * (2 * (span s : ℝ))^3

lemma normalization_pos (s : Finset ℕ) (K : ℝ) : 0 < normalization s K := by
  have h := span_ge s
  have : 0 < span s := by omega
  unfold normalization
  positivity

private lemma normalize_square {p q ℓ c K A x y : ℝ} (hq : 0 < q)
    (hK : 0 ≤ K) (hA : 0 ≤ A) (hcnt : p ≤ K * ℓ * c) (hmax : q ≤ A * p)
    (h : ℓ * (c / q) * ((p / q) * x)^2 ≤ y) :
    x^2 ≤ K * A^3 * y := by
  rw [show K * A^3 = K * A * A^2 by ring]
  exact normalize_window hq hA hK hcnt hmax hmax h

variable {s : Finset ℕ} {R P j : ℕ} {K η ε : ℝ}

/-- Use the uniform estimate at a prime characteristic between span P
and twice span P. This proof only invokes Bertrand's theorem to choose
the characteristic. -/
theorem unmarked_bound (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hR : 0 < R) (hP : threshold j R ≤ P)
    (hcnt : (P:ℝ) ≤ K * Real.log P * (primes P).card)
    (herr : ∀ {N : ℕ} [NeZero N], P ≤ N →
      loss j R * gowersNorm j (fluctuation j R P 0 N (N := N)) ≤ η)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    |unmarked P s C X n|^2 ≤ normalization s K * (loss j R * wordNorm j P C X n + η) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have hspan : 1 ≤ span s := (by decide : 1 ≤ 4).trans (span_ge s)
  have hspan' : 0 < span s := hspan
  obtain ⟨N, hn, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (span s * P) (by positivity)
  have : Fact N.Prime := ⟨hn⟩
  have hNp : P ≤ N := (Nat.le_mul_of_pos_left P hspan').trans hlo.le
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P by exact_mod_cast hP')
  have hcnt' : (P:ℝ) ≤ max K 1 * Real.log P * (primes P).card :=
    hcnt.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) (Nat.cast_nonneg _))
  have hmax : (N : ℝ) ≤ 2 * (span s : ℝ) * P := by
    rw [mul_assoc]
    exact_mod_cast hhi
  have he := unmarked_field hs hj hR hP hlo hC X n
  rw [mul_add] at he
  have he' := he.trans (add_le_add_right (herr hNp) _)
  exact normalize_square (Nat.cast_pos.mpr hn.pos)
    (zero_le_one.trans (le_max_right _ _)) (by positivity) hcnt' hmax he'

/-- A single threshold works for all observations, shifts in time and
positions of the sliding window. The order j may be any positive
integer at least the number of shifts. -/
theorem unmarked_small_of_order (hs : 0 ∈ s) (hj : s.card ≤ j)
    (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  have hj' : 0 < j := (card_pos.mpr ⟨0, hs⟩).trans_le hj
  let D := normalization s K
  have hD : 0 < D := normalization_pos _ _
  let η := ε^2 / (2*D)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨R, hR, hM⟩ := ((eventually_gt_atTop 0).and
    (eventually_loss_uniformity hj' hη)).exists
  refine ⟨η / loss j R, div_pos hη (loss_pos _ hR), ?_⟩
  filter_upwards [eventually_ge_atTop (threshold j R)] with P hP
  intro hcnt C hC X n hw
  have hval := unmarked_bound hs hj hR hP hcnt
    (fun hN => hM hP hN 0 _) hC X n
  have hw' : loss j R * wordNorm j P C X n ≤ η :=
    (le_div_iff₀' (loss_pos _ hR)).mp hw
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hε.le
  calc
    _ ≤ D * (η + η) := hval.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hw' _) hD.le)
    _ = ε ^ 2 := by unfold η; field_simp; ring

/-- The word and the sample are those in the ordinary-law reduction. -/
theorem unmarked_small (hs : 0 ∈ s) (K : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      (P:ℝ) ≤ K * Real.log P * (primes P).card →
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_small_of_order hs (le_max_left s.card 2) K hε

end Chowla.Sieve
