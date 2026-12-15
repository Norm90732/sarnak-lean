module

public import Chowla.Prefix.Recovery
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From the record alphabet to a prefix budget -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

/-- Storing one residue modulo the factorial suffices for every prime
and every initial divisor below `3 * K`. -/
theorem log_factorial_bound {K : ℕ} (hk : 9 ≤ K) :
    Real.log ((3*K).factorial : ℝ) ≤ (K : ℝ)^3 := by
  have h := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos (3*K)))
    (Nat.cast_le.mpr (Nat.factorial_le_pow (3*K)))
  rw [Nat.cast_pow, Real.log_pow] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (3*K)))
    (Nat.cast_nonneg _)).trans ?_)
  have hk' : (9 : ℝ) ≤ K := by exact_mod_cast hk
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hk' (sq_nonneg (K : ℝ))]

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The input is an aligned record alphabet of size `L b`. One offset and
two such records give the sliding dictionary for that bin prefix. -/
theorem budget_of_records (hP : 0 < P) (hK : 9 ≤ K) (hH : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hB : Fintype.card B ≤ K) (hM : A.M ≤ (3*K).factorial)
    (hlog : Real.log P ≤ K) (hN : 4 * (K : ℝ)^4 ≤ (primes P).card)
    (L : B → ℕ) (hcard : ∀ b, (D b).card ≤ P * A.H b * (L b)^2)
    (hL : ∀ b, 4 * (K : ℝ)^3 * Real.log (L b) ≤ (primes P).card) :
    A.Budget K D := by
  refine ⟨hH, hB,
    (Real.log_le_log (Nat.cast_pos.mpr A.hM) (Nat.cast_le.mpr hM)).trans (log_factorial_bound hK),
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hN, ?_⟩
  intro b
  have hd : 0 < (D b).card := card_pos.mpr ⟨_, hD b 0 0⟩
  have hR := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr hd) (Nat.cast_le.mpr (hcard b))
  have hp : 0 < (P : ℝ) := Nat.cast_pos.mpr hP
  have hh : 0 < (A.H b : ℝ) := Nat.cast_pos.mpr (A.H_pos b)
  have hl : 0 < L b := by
    by_contra! hl
    have h := hd.trans_le (hcard b)
    simp [Nat.eq_zero_of_le_zero hl] at h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hp.ne' hh.ne', Real.log_pow,
    Nat.cast_ofNat] at hR
  have h₀ := (Real.log_le_self hh.le).trans (Nat.cast_le.mpr (hH b))
  have h₁ := hR.trans (add_le_add (add_le_add hlog h₀) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (K:ℝ)^3), hL b, hN]

theorem W_mass_le {ε : ℝ} (hm : A.Mass ε) (u : Cut) (k : ℕ) (b : B) :
    I u k (fun _ n => A.W b n) ≤ k :=
  (I_mono u k (A.W_bdd b) (A.full_bdd b) (fun _ n => A.W_le b n)).trans_eq
    (A.full_mass u k b hm.unit)

end Family

end Chowla.Prefix
