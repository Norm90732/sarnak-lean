module

public import Chowla.Witness.Exact
public import Chowla.Extract.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # From prime progression energies to full-interval Gowers norms -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

variable {N P s M : ℕ} {f : ℤ → ℂ} {ε : ℝ}

/-- The gain after averaging over the whole dyadic prime band. -/
def joinedGain (s : ℕ) (ε : ℝ) : ℝ := ε ^ joinPower s / (2 * joinLoss s)

/-- A sufficient error budget at a given prime scale, with no unknown
    prime-count constants. -/
def joinError (s N P : ℕ) : ℝ :=
  cost s * (32 * (P : ℝ)^2 / N + 8 * Real.log P / P)

theorem joinedGain_pos (s : ℕ) (hε : 0 < ε) : 0 < joinedGain s ε := by
  have h := joinLoss_pos s
  unfold joinedGain
  positivity

theorem joinedGain_mono (s : ℕ) {δ : ℝ} (hε : 0 ≤ ε) (h : ε ≤ δ) :
    joinedGain s ε ≤ joinedGain s δ :=
  div_le_div_of_nonneg_right (pow_le_pow_left₀ hε h _)
    (mul_nonneg (by norm_num) (joinLoss_pos _).le)

theorem band_card (hP : 200^4 ≤ P) :
    (1 : ℝ) / (primes P).card ≤ 8 * Real.log P / P := by
  have h₀ : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have h₁ : (0 : ℝ) < (primes P).card := Nat.cast_pos.mpr (Finset.card_pos.mpr (band_nonempty hP))
  rw [div_le_div_iff₀ h₁ h₀, one_mul]
  exact Sieve.prime_count hP

theorem prime_coprime (P : ℕ) (p : ℕ) (hp : p ∈ primes P) (q : ℕ) (hq : q ∈ primes P)
    (hn : p ≠ q) : p.Coprime q :=
  (Nat.coprime_primes (mem_primes.mp hp).2 (mem_primes.mp hq).2).mpr hn

theorem window_gowers_le_one (hs : 0 < s) (N : ℕ) (hu : ∀ x, ‖f x‖ ≤ 1) :
    finiteSupportGowersNorm s (window N) f ≤ 1 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  have h := window_fits (show 10 * N ≤ 10 * N + 1 by omega)
  exact Direct.finiteSupportGowersNorm_le_one_of_embedding h.reflects j f (fun x _ => hu x)

theorem join_gain (s : ℕ) {u e : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : ε ^ joinPower s ≤ joinLoss s * (u ^ (2 ^ joinOrder s) + e))
    (he : e ≤ joinedGain s ε) :
    joinedGain s ε ≤ u := by
  have hl := joinLoss_pos s
  have hm : u ^ (2 ^ joinOrder s) ≤ u := by
    simpa only [pow_one] using pow_le_pow_of_le_one hu hu'
      (show 1 ≤ (2 : ℕ) ^ joinOrder s from Nat.succ_le_of_lt (by positivity))
  have h₁ := h.trans (mul_le_mul_of_nonneg_left (add_le_add hm he) hl.le)
  unfold joinedGain at *
  rw [div_le_iff₀ (by positivity : 0 < 2 * joinLoss s)]
  have h₂ : joinLoss s * (ε ^ joinPower s / (2 * joinLoss s)) =
      ε ^ joinPower s / 2 := by field_simp
  rw [mul_add, h₂] at h₁
  linarith

/-- One full dyadic prime band with arbitrary common padding. -/
theorem high_rows (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hM : 0 < M) (hMN : M ≤ N) (hcover : N ≤ P * M)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s M (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have h := join_rows hs (by omega : 0 < P) hN (band_nonempty hP)
    (fun _ h => (mem_primes.mp h).1) (prime_coprime P) hf hu hM hMN hcover
  refine join_gain s (window_gowers_nonneg (joinOrder_pos hs) N f)
    (window_gowers_le_one (joinOrder_pos hs) N hu) ((pow_le_pow_left₀ hε hrow _).trans h) ?_
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (band_card hP)) (cost_nonneg _)) he

/-- Specialization to the least common row length covering all classes. -/
theorem high_padded (hs : 0 < s) (hP : 200^4 ≤ P) (hN : 4 * P ≤ N)
    (hf : Supported N f) (hu : ∀ x, ‖f x‖ ≤ 1)
    (hε : 0 ≤ ε) (hrow : ε ≤ rows s (padded N P) (primes P) f)
    (he : joinError s N P ≤ joinedGain s ε) :
    joinedGain s ε ≤ finiteSupportGowersNorm (joinOrder s) (window N) f := by
  have hp : 0 < P := by omega
  have heq : padded N P = rowLength N P 0 := by simp [padded, rowLength]
  obtain ⟨hM, hMN, hcover⟩ := rowLength_spec hp (by omega : P ≤ N) (by omega : 0 < P)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  exact high_rows hs hP hN hf hu hM hMN hcover hε hrow he

end Chowla.Witness
