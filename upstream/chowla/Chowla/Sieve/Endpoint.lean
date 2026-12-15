module

public import Chowla.Sieve.Unmarked
public import Chowla.Sieve.PrimeCount
public import Chowla.Law.Deduction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # From ordinary windows to the wave detection criterion

A window threshold works for every sufficiently large prime scale. No
prime-counting hypothesis is needed. The order of the starting norm can
be increased to suit the choice of inverse theorem. -/

@[expose] public section
noncomputable section
open Finset Filter OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

variable {s : Finset ℕ} {j P : ℕ} {ε δ κ : ℝ} {C : Obs}

theorem elementary_prime_count : PrimeCount := eventually_prime_count

theorem unmarked_uniform_of_order (hs : 0 ∈ s) (hj : s.card ≤ j) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := unmarked_small_of_order hs hj 8 hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h, eventually_prime_count] with P hP hc
  exact fun hC => hP hc hC

/-- The ordinary sample bound, with all time and observation parameters
quantified after the lower cutoff on P. -/
theorem unmarked_uniform (hs : 0 ∈ s) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ P : ℕ in atTop,
      ∀ {C : Obs}, UnitBound C → ∀ X n,
        finiteSupportGowersNorm (max s.card 2) (Ico 0 (P : ℤ))
          (fun v => (C X (n+v.toNat) : ℂ)) ≤ δ → |unmarked P s C X n| ≤ ε :=
  unmarked_uniform_of_order hs (le_max_left _ _) hε

private lemma abs_mean_le_one {ι : Type*} (T : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ T, |f i| ≤ 1) : |𝔼 i ∈ T, f i| ≤ 1 := by
  by_cases h : T.Nonempty
  · exact (abs_expect_le T f).trans ((expect_le_expect
      (g := fun _ => (1:ℝ)) hf).trans_eq (expect_const h _))
  simp [not_nonempty_iff_eq_empty.mp h]

theorem unit_unmarked (P : ℕ) (s : Finset ℕ) (hC : UnitBound C) :
    UnitBound (unmarked P s C) := by
  intro X n
  refine abs_mean_le_one _ _ fun p hp => abs_mean_le_one _ _ fun v _ => ?_
  exact ((unit_factor hp).mul (hC.step s p v)) X n

/-- A pointwise inverse theorem only needs to exhibit a large wave sum
on the words above the threshold. -/
theorem unmarked_wave_bound {J : Type*} [Fintype J] [Nonempty J]
    (hP : 0 < P) (hC : UnitBound C) (hε : 0 < ε) (hκ : 0 < κ)
    (hsmall : ∀ X n, wordNorm j P C X n ≤ δ → |unmarked P s C X n| ≤ ε)
    (W : J → Fin P → ℂ)
    (hlarge : ∀ X n, δ < wordNorm j P C X n →
      κ * P ≤ waveMax W (fun _ _ => 1) C X n) :
    ∀ X n, |unmarked P s C X n| ≤ ε + κ⁻¹/P * waveMax W (fun _ _ => 1) C X n := by
  intro X n
  rcases le_or_gt (wordNorm j P C X n) δ with h | h
  · exact (hsmall X n h).trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (waveMax_nonneg _ _ _ _ _)))
  · apply (unit_unmarked P s hC X n).trans
    apply le_add_of_nonneg_of_le hε.le
    calc
      (1:ℝ) = κ⁻¹/P * (κ * P) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hlarge X n h) (by positivity)

/-- A large word norm forces a wave from a finite family. The family
can depend on the sliding dictionary. The marked pairing uses the same
family in the fixed law u. -/
def WaveDetection (u : Cut) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ κ : ℝ, 0 < κ ∧
    ∀ η : ℝ, 0 < η → ∀ᶠ P : ℕ in atTop,
      ∀ (C : Obs) (D : Finset (Fin P → ℝ)), UnitBound C → Slides P C D →
        ∃ (d : ℕ) (W : Fin (d+1) → Fin P → ℂ),
          (∀ i m, ‖W i m‖ ≤ 1) ∧
          I u (2*P) (waveMax W (markMean P) (fun _ n => L n)) ≤ η * P^2 ∧
          ∀ X n, δ < wordNorm j P C X n → κ * P ≤ waveMax W (fun _ _ => 1) C X n

theorem detection_of_waves {u : Cut} (hs : 0 ∈ s) (hj : s.card ≤ j)
    (hw : WaveDetection u j) : Detection u s := by
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := unmarked_uniform_of_order hs hj hε
  obtain ⟨κ, hκ, h⟩ := hw δ hδ
  refine ⟨κ⁻¹, inv_pos.mpr hκ, fun η hη => ?_⟩
  filter_upwards [eventually_gt_atTop 0, hsmall, h η hη] with P hP hlow hhigh
  intro C D hC hD
  obtain ⟨d, W, hW, hI, hlarge⟩ := hhigh C D hC hD
  exact ⟨d, W, hW, hI, unmarked_wave_bound hP hC hε hκ (hlow hC) W hlarge⟩

theorem shifted_of_recovery_waves (hr : ∀ u : Cut, Recovery u)
    (hw : ∀ (u : Cut) (j : ℕ), 2 ≤ j → WaveDetection u j) :
    ShiftChowla :=
  shifted_of_recovery_detection elementary_prime_count hr fun u s hs =>
    detection_of_waves hs (le_max_left s.card 2) (hw u _ (le_max_right _ _))

end Chowla.Sieve
