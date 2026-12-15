module

public import Chowla.Witness.Period

/-! # Concatenating coprime arithmetic progressions

A quantitative bound valid with exact individual progression lengths
and also when the rows have been padded by zeros to a common length.
The constants and exponents are independent of all scale parameters.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Gowers order after concatenating one repeated block of order s. -/
def joinOrder (s : ℕ) : ℕ := 2 ^ s - 1

def joinPower (s : ℕ) : ℕ := (s + 2) * 2 ^ depth s

def joinLoss (s : ℕ) : ℝ := transferLoss s ^ (2 ^ depth s)

theorem joinOrder_pos (hs : 0 < s) : 0 < joinOrder s :=
  Nat.sub_pos_of_lt (one_lt_pow₀ (by decide) hs.ne')

theorem joinPower_pos (s : ℕ) : 0 < joinPower s := by unfold joinPower; positivity

theorem joinLoss_pos (s : ℕ) : 0 < joinLoss s := pow_pos (transferLoss_pos s) _

/-- The cyclic box bound after transport back to the integer word. -/
theorem global_upper {L : ℕ} [NeZero L] (hs : 0 < s)
    (hP : 0 < P) (hN : 4 * P ≤ N) (hl : 10 * N ≤ L)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, gridPower s L p f) ^ (2 ^ depth s) ≤
      finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card) := by
  have hL : 4 * P ≤ L := by omega
  have hplaced : ∀ x, ‖placed L f x‖ ≤ 1 := fun _ => hu _
  refine (cyclic_join hP hL hS hband hc hs hplaced).trans (add_le_add ?_ ?_)
  · rw [placed_eq hf hl]
    refine pow_le_pow_left₀ ?_ ((window_fits hl).gowersNorm_le (joinOrder_pos hs) f) _
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (joinOrder_pos hs).ne'
    rw [hj]
    exact gowersNorm_nonneg _ _
  · apply mul_le_mul_of_nonneg_left _ (cost_nonneg _)
    refine add_le_add ?_ le_rfl
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < N))
      (by exact_mod_cast (by omega : N ≤ L))

/-- Quantitative concatenation, allowing an independent amount of zero
    padding for each progression. -/
theorem join (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hm : ∀ p ∈ S, ∀ a < p, 0 < m p a ∧ m p a ≤ N ∧ N ≤ a + p * m p a) :
    rowEnergy s m S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  have hδ := rowEnergy_nonneg hs m S f
  have hps (p : ℕ) (hp : p ∈ S) : 0 < p ∧ p ≤ N := by
    obtain ⟨h, h'⟩ := hband p hp
    omega
  rcases hδ.eq_or_lt with he | hpos
  · rw [← he, zero_pow (joinPower_pos s).ne']
    have h₀ := joinLoss_pos s
    have h₁ := window_gowers_nonneg (joinOrder_pos hs) N f
    have h₂ := cost_nonneg s
    positivity
  obtain ⟨L, hl, hb, hd⟩ := choose_period s (by omega : 0 < N) hpos
    (rowEnergy_le_one hs m hS (fun p hp => (hps p hp).1) hu)
  let : NeZero L := ⟨by omega⟩
  have hh := mean_lower hs hl hf hu hS hps hm
  have ha := absorb s hδ (by positivity) hb hd hh
  rw [joinPower, pow_mul, joinLoss]
  refine (pow_le_pow_left₀ (pow_nonneg hδ _) ha (2 ^ depth s)).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (global_upper hs hP hN hl hS hband hc hf hu)
    (pow_nonneg (transferLoss_pos s).le _)

/-- Equal-length zero-padded progressions as used in both extraction cases. -/
theorem join_rows {M : ℕ} (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M) :
    rows s M S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  refine join (m := fun _ _ => M) hs hP hN hS hband hc hf hu ?_
  intro p hp a _
  exact ⟨hM, hMN, (hcover.trans (Nat.mul_le_mul_right _ (hband p hp).1)).trans
    (Nat.le_add_left _ _)⟩

end Chowla.Witness
