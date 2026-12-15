module

public import Chowla.Raising.Powers

/-! # Fitting complete periods and freezing the harmonic weight -/

@[expose] public section
noncomputable section
open Finset
open Real (log exp)

namespace Chowla.Raise.Stage
open Levels

variable {S : Stage} {u z C : ℝ} {W : Waves}

/-- The integer product period has logarithm at most `2B log(2B)`. -/
lemma modulus_log (hp : ∀ p ∈ S.P, Nat.Prime p)
    (hb : ∀ p ∈ S.P, p ≤ 2*S.B) (hB : 0 < S.B) :
    log (S.Q:ℝ) ≤ 2*S.B * log (2*(S.B:ℝ)) := by
  have hcard : S.P.card ≤ 2*S.B := by
    have hsub : S.P ⊆ Icc 1 (2*S.B) :=
      fun p h => mem_Icc.mpr ⟨(hp p h).pos, hb p h⟩
    simpa using card_le_card hsub
  have hB' : (1:ℝ) ≤ S.B := by exact_mod_cast hB
  have h₀ : ∀ p ∈ S.P, (p:ℝ) ≠ 0 := fun p hm => by exact_mod_cast (hp _ hm).ne_zero
  rw [Q, Erase.modulus, Nat.cast_prod, Real.log_prod h₀]
  calc
    _ ≤ ∑ _p ∈ S.P, log (2 * (S.B:ℝ)) :=
      sum_le_sum fun p hm => Real.log_le_log (Nat.cast_pos.mpr (hp _ hm).pos)
        (by exact_mod_cast hb _ hm)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by linarith))

lemma drift_identity (hB : 0 < S.B) :
    S.drift * (S.B:ℝ)^2 = (32 * S.Q * S.h * (S.B:ℝ)^2) / S.X := by
  have hb : (S.B:ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [drift, span, N, Y, Nat.cast_mul, Nat.cast_mul]
  field_simp

namespace Room

variable (h : S.Room u z)
include h

lemma log_size : u^11 ≤ (S.B:ℝ) / 100 := by
  have hv := mul_le_mul_of_nonneg_right h.large (pow_pos h.pos 11).le
  have hp := pow_le_pow_right₀ h.one (by decide : 12 ≤ 100)
  linarith only [hv, hp, h.base]

lemma drift_fit (hp : ∀ p ∈ S.P, Nat.Prime p) (hb : ∀ p ∈ S.P, p ≤ 2*S.B)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) :
    S.drift * (S.B:ℝ)^2 ≤ exp (-z) := by
  have hv := h.log_size
  have hB : (0:ℝ) < S.B := Nat.cast_pos.mpr h.base_pos
  have hH : (0:ℝ) < S.h := Nat.cast_pos.mpr h.length_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr (Erase.modulus_pos hp)
  have hl : log S.Q ≤ (S.B:ℝ)^2 / 50 := by
    refine (modulus_log hp hb h.base_pos).trans ?_
    linarith only [mul_le_mul_of_nonneg_left (h.log_twice.trans hv) hB.le]
  have h₁ := (Real.log_le_log hH (by linarith : (S.h:ℝ) ≤ 4*S.h)).trans h.logLength
  have h₂ := h.logBase.trans (pow_le_pow_right₀ h.one (by decide : 10 ≤ 11))
  have h₃ : z ≤ u := by linarith [Real.add_one_le_exp z,h.cost]
  have h₄ : log 32 ≤ 32 := Real.log_le_self (by norm_num)
  have h₅ : 100 * (S.B:ℝ) ≤ (S.B:ℝ)^2 :=
    by nlinarith only [mul_le_mul_of_nonneg_right (h.large.trans h.base_large) hB.le]
  rw [drift_identity h.base_pos, div_le_iff₀ hX]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hH.ne',
    Real.log_mul (by norm_num) hQ.ne', Real.log_pow, Real.log_mul (Real.exp_pos _).ne' hX.ne',
    Real.log_exp, Nat.cast_ofNat]
  linarith only [hl,h₁,h₂,h₃,h₄,h₅,hv,hx,h.base_large,h.large]

lemma drift_width (hξ : exp (-z) ≤ S.ξ) (hfit : S.drift * (S.B:ℝ)^2 ≤ exp (-z)) :
    S.drift ≤ (2:ℝ)^S.ξ - 1 := by
  have hb : 2 ≤ (S.B:ℝ)^2 := by nlinarith [h.large.trans h.base_large]
  have h₁ : S.drift ≤ S.ξ/2 := by
    rcases le_or_gt S.drift 0 with hd | hd
    · exact hd.trans (by linarith [Real.exp_pos (-z)])
    linarith [mul_le_mul_of_nonneg_left hb hd.le]
  have h₂ : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h₃ := mul_le_mul_of_nonneg_right h₂ ((Real.exp_pos _).le.trans hξ)
  linarith [Real.add_one_le_exp (log 2 * S.ξ)]

/-- The remaining geometric hypotheses provide a valid stage and the
complete numerical budget. -/
theorem valid_and_budget
    (hp : ∀ p ∈ S.P, Nat.Prime p) (hne : S.P.Nonempty)
    (hb : ∀ p ∈ S.P, S.B ≤ p) (hb' : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ)^S.ξ)
    (hcop : ∀ p ∈ S.P, Nat.Coprime p S.N) (hξ : exp (-z) ≤ S.ξ) (hξ' : S.ξ ≤ 1)
    (hX : 0 < S.X) (hx : (S.B:ℝ)^2 ≤ log S.X) (hC : 0 ≤ C) (hCu : C ≤ u) :
    S.Valid ∧ S.Budget z (samples u) (S.h:ℝ)⁻¹ (C * log (4 * S.h)) (exp (-z)) := by
  have hb₂ : ∀ p ∈ S.P, p ≤ 2*S.B := by
    intro p hm
    have h₂ : (2:ℝ)^S.ξ ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ'
    have h₃ := (hb' p hm).trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))
    rw [mul_comm] at h₃
    exact_mod_cast h₃
  have hg := h.drift_fit hp hb₂ hX hx
  exact ⟨⟨hp,hne,h.base_pos,h.length_pos,hX,(Real.exp_pos _).le.trans hξ,hξ',
    hb,hb',hcop,h.drift_width hξ hg⟩,h.budget hC hCu hg⟩

end Room
end Chowla.Raise.Stage

