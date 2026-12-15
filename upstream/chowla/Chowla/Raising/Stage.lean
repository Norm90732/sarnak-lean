module

public import Chowla.Raising.Inputs
public import Chowla.Entropy.PrimeRows
public import Chowla.Erase.CRT
public import Chowla.Levels.Cross

/-! # The two adjacent block lengths of a raising step -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Levels.Band Levels.Harmonic Entropy.Row

/-- Data for one raising step. The lower center and block length are
`X,h`, and the upper ones are `B*X,B*h`. -/
structure Stage where
  P : Finset ℕ
  B : ℕ
  h : ℕ
  X : ℝ
  ξ : ℝ

namespace Stage

variable (S : Stage)

def N := S.B * S.h
def Y := (S.B : ℝ) * S.X
def Q := Erase.modulus S.P
def span := S.Q * S.N
def drift := 32 * (S.span : ℝ) / S.Y
def w (p : S.P) : ℝ := weight S.P p.val

/-- A full residue period of aligned blocks fits into the permitted
enlargement of the harmonic window. -/
structure Valid : Prop where
  prime : ∀ p ∈ S.P, Nat.Prime p
  nonempty : S.P.Nonempty
  base : 0 < S.B
  length : 0 < S.h
  center : 0 < S.X
  width : 0 ≤ S.ξ
  narrow : S.ξ ≤ 1
  lower : ∀ p ∈ S.P, S.B ≤ p
  upper : ∀ p ∈ S.P, (p:ℝ) ≤ S.B * (2:ℝ) ^ S.ξ
  coprime : ∀ p ∈ S.P, Nat.Coprime p S.N
  small : S.drift ≤ (2:ℝ) ^ S.ξ - 1

variable {S}

namespace Valid

lemma Ypos (h : S.Valid) : 0 < S.Y := mul_pos (Nat.cast_pos.mpr h.base) h.center

lemma Npos (h : S.Valid) : 0 < S.N := Nat.mul_pos h.base h.length

lemma Qpos (h : S.Valid) : 0 < S.Q := Erase.modulus_pos h.prime

lemma spanpos (h : S.Valid) : 0 < S.span := Nat.mul_pos h.Qpos h.Npos

lemma width_one (h : S.Valid) : 1 ≤ (2:ℝ)^S.ξ := Real.one_le_rpow (by norm_num) h.width

lemma width_two (h : S.Valid) : (2:ℝ)^S.ξ ≤ 2 := by
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) h.narrow

lemma drift_pos (h : S.Valid) : 0 < S.drift := by
  have := h.Ypos
  have := h.spanpos
  unfold drift
  positivity

lemma drift_le (h : S.Valid) : S.drift ≤ 1 := by linarith [h.small, h.width_two]

lemma span_le (h : S.Valid) : 32 * (S.span : ℝ) ≤ S.Y := (div_le_one h.Ypos).mp h.drift_le

lemma prime_le (h : S.Valid) {p : ℕ} (hp : p ∈ S.P) : p ≤ 2 * S.B := by
  have ht := (h.upper p hp).trans (mul_le_mul_of_nonneg_left h.width_two (Nat.cast_nonneg _))
  rw [mul_comm] at ht
  exact_mod_cast ht

lemma geo (h : S.Valid) : Geometry S.N S.B (fun p : S.P => p.val) where
  hN := h.Npos
  hPN := Nat.le_mul_of_pos_right _ h.length
  hq := fun p => (h.prime _ p.property).pos
  hqP := fun p => h.prime_le p.property
  hcop := fun i j hij => (Nat.coprime_primes (h.prime _ i.property) (h.prime _ j.property)).mpr
    (fun e => hij (Subtype.ext e))

lemma edge (h : S.Valid) : Edge S.P S.X S.Y S.h S.N S.ξ :=
  Edge.of_band h.prime h.nonempty h.center h.length h.base rfl rfl h.width h.narrow
    (fun p hp => ⟨by exact_mod_cast h.lower p hp, h.upper p hp⟩)

lemma weight_sum (h : S.Valid) : ∑ p : S.P, S.w p = 1 := by
  rw [show (∑ p : S.P, S.w p) = ∑ p ∈ S.P, weight S.P p from
    sum_coe_sort S.P (weight S.P)]
  exact sum_weight h.prime h.nonempty

lemma weight_max (h : S.Valid) (p : S.P) : S.w p ≤ 2 / Fintype.card S.P := by
  have hp : (0:ℝ) < p.val := Nat.cast_pos.mpr (h.prime _ p.property).pos
  have hm := mass_pos h.prime h.nonempty
  have hc : (0 : ℝ) < Fintype.card S.P := by
    rw [Fintype.card_coe]
    exact_mod_cast card_pos.mpr h.nonempty
  rw [w, weight, div_le_div_iff₀ (mul_pos hp hm) hc, one_mul, Fintype.card_coe]
  calc
    _ = ∑ q ∈ S.P, (1:ℝ) := by simp
    _ ≤ ∑ q ∈ S.P, 2 * (p.val:ℝ) * (1 / (q:ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      rw [← mul_div_assoc, mul_one, one_le_div (Nat.cast_pos.mpr (h.prime q hq).pos)]
      exact_mod_cast (h.prime_le hq).trans (Nat.mul_le_mul_left 2 (h.lower _ p.property))
    _ = _ := by rw [← mul_sum, mul_assoc, mass]

end Valid

lemma w_nonneg (S : Stage) (p : S.P) : 0 ≤ S.w p := weight_nonneg _ _

end Stage
end Chowla.Raise

