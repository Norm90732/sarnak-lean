module

public import Chowla.Witness.Error

/-! # Lower bounds from normalized row Gowers norms

The rows may have their exact lengths or any larger padding up to the
ambient word length. The cube-count bound is uniform in the choice of
padding.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {L N p a M s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Average of normalized row energies with possibly varying lengths. -/
def rowEnergy (s : ℕ) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) : ℝ :=
  𝔼 p ∈ S, 𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)

theorem window_gowers_nonneg (hs : 0 < s) (M : ℕ) (f : ℤ → ℂ) :
    0 ≤ finiteSupportGowersNorm s (window M) f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * M ≤ 10 * M + 1 by omega)
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  exact restrictedGowersNorm_nonneg _ _ _

theorem rowEnergy_nonneg (hs : 0 < s) (m : ℕ → ℕ → ℕ) (S : Finset ℕ) (f : ℤ → ℂ) :
    0 ≤ rowEnergy s m S f :=
  Finset.expect_nonneg fun _ _ => Finset.expect_nonneg fun _ _ =>
    pow_nonneg (window_gowers_nonneg hs _ _) _

theorem rowEnergy_le_one (hs : 0 < s) (m : ℕ → ℕ → ℕ) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p) (hu : ∀ x, ‖f x‖ ≤ 1) :
    rowEnergy s m S f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  apply Finset.expect_le hS
  intro p hp'
  apply Finset.expect_le ⟨0, Finset.mem_range.mpr (hp p hp')⟩
  intro a _
  have h := window_fits (show 10 * m p a ≤ 10 * m p a + 1 by omega)
  exact Direct.finiteSupportGowersNorm_pow_le_one_of_embedding h.reflects j
    (strand p a f) (fun _ _ => hu _)

/-- The cost of normalizing a single progression by the number of its cubes. -/
def cubeLoss (s : ℕ) : ℝ := (2 * ((s : ℝ) + 1)) ^ (s + 1)

theorem cubeLoss_pos (s : ℕ) : 0 < cubeLoss s := by
  unfold cubeLoss
  positivity

theorem cover_count (s : ℕ) (ha : a < p) (hM : 0 < M) (hm : N ≤ a + p * M) :
    (N : ℝ) ^ (s + 1) ≤ cubeLoss s * (p : ℝ) ^ (s + 1) * Nat.card (Cube s M) := by
  have hpm : p ≤ p * M := Nat.le_mul_of_pos_right p hM
  have h : N ≤ 2 * p * M := by rw [mul_assoc]; omega
  have hu : N ^ (s + 1) ≤ (2 * (s + 1)) ^ (s + 1) * p ^ (s + 1) * Nat.card (Cube s M) := by
    calc
      _ ≤ (2 * p * M) ^ (s + 1) := Nat.pow_le_pow_left h _
      _ = (2 * p) ^ (s + 1) * M ^ (s + 1) := mul_pow _ _ _
      _ ≤ (2 * p) ^ (s + 1) * ((s + 1) ^ (s + 1) * Nat.card (Cube s M)) :=
        Nat.mul_le_mul_left _ (card_cube_lower s hM)
      _ = _ := by rw [mul_pow, mul_pow]; ring
  unfold cubeLoss
  exact_mod_cast hu

variable [NeZero L]

theorem strand_moment (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    (gowersMoment s (placed L (strand p a f))).re =
      (Nat.card (Cube s M) : ℝ) * rowNorm s M f p a ^ (2^s) / (L : ℝ) ^ (s + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have hl' : 10 * M ≤ L := by omega
  have he : (window M).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have h := (window_fits hl').reflects
  rw [placed_eq (support_strand hf ha hm) hl', gowersMoment_imageExtension_re h, ZMod.card,
      ← finiteSupportGowersNorm_pow_mul_count h he]
  rfl

theorem individual_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (ha : a < p) (hM : 0 < M) (hMN : M ≤ N) (hm : N ≤ a + p * M) :
    ((N : ℝ) / L) ^ (s + 1) * rowNorm s M f p a ^ (2^s) ≤
      cubeLoss s * (p : ℝ) ^ (s + 1) * (gowersMoment s (placed L (strand p a f))).re := by
  have hrow : 0 ≤ rowNorm s M f p a := window_gowers_nonneg hs _ (strand p a f)
  rw [strand_moment hs hl hf ha hM hMN hm, div_pow, div_mul_eq_mul_div, ← mul_div_assoc,
    ← mul_assoc _ (Nat.card (Cube s M) : ℝ)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (cover_count s ha hM hm)
    (pow_nonneg hrow _)) (by positivity)

theorem row_lower (hs : 0 < s) (hl : 10 * N ≤ L) (hf : Supported N f)
    (hp : 0 < p) (hm : ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) *
      (𝔼 a ∈ Finset.range p, rowNorm s (m p a) f p a ^ (2^s)) ≤ cubeLoss s * rowPower s L p f := by
  rw [Finset.mul_expect]
  have hp' : (p : ℝ) ≠ 0 := by positivity
  calc
    _ ≤ 𝔼 a ∈ Finset.range p, cubeLoss s * (p : ℝ) ^ (s + 1) *
          (gowersMoment s (placed L (strand p a f))).re := by
      apply Finset.expect_le_expect
      intro a ha
      obtain ⟨h₀, h₁, h₂⟩ := hm a (Finset.mem_range.mp ha)
      exact individual_lower hs hl hf (Finset.mem_range.mp ha) h₀ h₁ h₂
    _ = _ := by
      rw [← Finset.mul_expect, Finset.expect_eq_sum_div_card, Finset.card_range, rowPower, pow_succ]
      field_simp

/-- Lower bound for the cyclic mean before choosing the period. -/
theorem mean_lower (hs : 0 < s) (hl : 10 * N ≤ L)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) (hS : S.Nonempty)
    (hp : ∀ p ∈ S, 0 < p ∧ p ≤ N)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    ((N : ℝ) / L) ^ (s + 1) * rowEnergy s m S f ≤
      cubeLoss s * ((𝔼 p ∈ S, gridPower s L p f) + leakage s * ((N : ℝ) / L) ^ (s + 2)) := by
  rw [rowEnergy, Finset.mul_expect,
    ← Finset.expect_const hS (leakage s * ((N : ℝ) / L) ^ (s + 2)),
    ← Finset.expect_add_distrib, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro p hp'
  obtain ⟨hp₀, hpN⟩ := hp p hp'
  refine (row_lower hs hl hf hp₀ (hm p hp')).trans ?_
  apply mul_le_mul_of_nonneg_left _ (cubeLoss_pos _).le
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (by
    rw [abs_sub_comm]; exact power_error hp₀ hpN hl hf hu s))

end Chowla.Witness
