module

public import Chowla.Extract.High
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted extraction on finite blocks

Pass to the uniform prime band by diluting each test individually and
setting all unused tests to zero. The loss is at most the largest ratio
of a prime weight to its mass under the uniform law on the whole band. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators Classical ComplexConjugate

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise
open Chowla.Entropy Chowla.Entropy.Row Chowla.Levels

variable {N P s : ℕ} {S T : Finset ℕ} {D : ℝ} {w : S → ℝ} {W : IntegerWaves}
  {B : Fin N → ℂ} {v : ∀ _p : S, Fin N → ℂ}

/-- Pad a finite block by zero on both sides. -/
def padWord (B : Fin N → ℂ) (x : ℤ) : ℂ :=
  if h : 0 ≤ x ∧ x < N then B ⟨x.toNat,by omega⟩ else 0

theorem padWord_supported (B : Fin N → ℂ) : Supported N (padWord B) := by
  intro x hx
  exact dite_eq_right (fun h => hx (mem_Ico.mpr h))

theorem padWord_bound (hB : ∀ i, ‖B i‖ ≤ 1) (x : ℤ) : ‖padWord B x‖ ≤ 1 := by
  unfold padWord
  split
  · exact hB _
  · simp

@[simp] theorem padWord_apply (i : Fin N) : padWord B (i.val : ℤ) = B i := by
  rw [padWord, dite_eq_left (by omega)]
  simp

theorem padWord_pair (B : Fin N → ℂ) (C : ℤ → ℂ) :
    finiteCorrelation (window N) (padWord B) C = pair B (fun i => C i.val) := by
  have hw : (window N).card = N := by rw [Reverse.window, Int.card_Ico]; omega
  simp only [finiteCorrelation, expect_eq_sum_div_card, hw, pair, cav, uniformLaw,
    Fintype.card_fin, Complex.ofReal_inv, Complex.ofReal_natCast, ← mul_sum,
    div_eq_inv_mul, Complex.star_def]
  symm
  apply congrArg ((N:ℂ)⁻¹ * ·)
  refine sum_bij (fun i _ => (i.val : ℤ)) ?_ ?_ ?_ ?_
  · exact fun i _ => mem_Ico.mpr (by omega)
  · intro i _ j _ h
    exact Fin.ext (by omega)
  · intro x hx
    have := mem_Ico.mp hx
    exact ⟨⟨x.toNat,by omega⟩, mem_univ _, by dsimp; omega⟩
  · intro i _
    simp only [padWord_apply]

def dilute (T : Finset ℕ) (D : ℝ) (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ)
    (p : T) (n : Fin N) : ℂ :=
  if hp : p.val ∈ S then
    ((T.card : ℝ) * w ⟨p,hp⟩ / D) • v ⟨p,hp⟩ n
  else 0

theorem dilute_localRows (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, (T.card : ℝ) * w p ≤ D) (hv : LocalRows W.toWaves S N 1 v) :
    LocalRows W.toWaves T N 1 (dilute T D w v) := by
  intro p b
  by_cases hp : p.val ∈ S
  · obtain ⟨a,ha,he⟩ := hv ⟨p,hp⟩ b
    let t := (T.card : ℝ) * w ⟨p,hp⟩ / D
    have ht : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hw _)) hD.le
    have ht' : t ≤ 1 := (div_le_one hD).mpr (hcap _)
    refine ⟨t • a, (ha.scale t).mono (by simpa) (by simpa), ?_⟩
    intro n hn
    rw [dilute, dite_eq_left hp, he _ hn]
    rfl
  · refine ⟨0,Waves.Scaled.zero _ _,?_⟩
    intro n _
    rw [dilute, dite_eq_right hp]
    rfl

theorem dilute_mean (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (n : Fin N) :
    (D:ℂ) * (𝔼 p ∈ T, extend (dilute T D w v) p n.val) =
      cav w (fun p => v p n) := by
  have htc : (T.card:ℂ) ≠ 0 := by exact_mod_cast (card_pos.mpr hT).ne'
  have hdc : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  let F (p : ℕ) := extend (dilute T D w v) p n.val
  have hz : ∀ p ∈ T, p ∉ S → F p = 0 := by
    intro p hp h
    unfold F
    rw [extend, dite_eq_left hp, dite_eq_left (by omega), dilute, dite_eq_right h]
  rw [expect_eq_sum_div_card, ← sum_subset hst hz, ← sum_coe_sort S F, sum_div, mul_sum, cav]
  refine sum_congr rfl fun p _ => ?_
  unfold F
  rw [extend, dite_eq_left (hst p.property), dite_eq_left (by omega), dilute,
    dite_eq_left p.property, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_natCast]
  simp only [Int.toNat_natCast, Fin.eta]
  field_simp

theorem dilute_pair (hD : 0 < D) (hst : S ⊆ T) (hT : T.Nonempty)
    (w : S → ℝ) (v : ∀ _p : S, Fin N → ℂ) (B : Fin N → ℂ) :
    D * ‖finiteCorrelation (window N) (padWord B)
          (fun x => 𝔼 p ∈ T, extend (dilute T D w v) p x)‖ =
      ‖pair B (fun n => cav w (fun p => v p n))‖ := by
  have hd : ‖(D:ℂ)‖ = D := by rw [Complex.norm_real, Real.norm_of_nonneg hD.le]
  rw [padWord_pair]
  conv_lhs => lhs; rw [← hd]
  rw [← norm_mul]
  apply congrArg norm
  rw [pair, pair, ← mul_cav]
  refine cav_congr fun n => ?_
  rw [← dilute_mean hD hst hT w v n, map_mul, Complex.conj_ofReal, mul_left_comm]

end Chowla.Extract
