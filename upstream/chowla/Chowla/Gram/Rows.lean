module

public import Chowla.Gram.Exponential
public import Chowla.Gram.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Prime rows in blocks of arbitrary length

A prime much larger than the block gives a sparse row, while a prime
smaller than the block gives a row of bounded mass. The same estimate
covers both using the first moment and a pointwise bound.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos maximum row row_mod row_sum)
open Levels Levels.Band

variable {H p : ℕ} {P : Finset ℕ} {T α t : ℝ} {a : Word}

private lemma mark_total (hp : 0 < p) (H z : ℕ) :
    ∑ v ∈ range H, Erase.mark p (z+v) ≤ (H:ℝ)+p := by
  have hf : Periodic (fun i => Erase.mark p (z+i)) p := by
    intro i
    simp [Erase.mark, ← Nat.add_assoc]
  have hb := range_bound hp hf (fun i => Erase.mark_nonneg p _) H
  rwa [periodMean,Erase.sum_mark_comm hp,div_self (by positivity : (p:ℝ) ≠ 0),mul_one] at hb

private lemma row_majorant (hh : 0 < H) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (p z : ℕ) :
    ‖row H p a z‖ * (H:ℝ) ≤ ∑ v ∈ range H, (Erase.mark p (z+v)+1)*T := by
  rw [row,norm_div,Complex.norm_natCast,div_mul_cancel₀ _ (by positivity)]
  refine (norm_sum_le _ _).trans <| sum_le_sum fun v hv => ?_
  rw [norm_mul]
  apply mul_le_mul _ (ha v hv) (norm_nonneg _) (by have := Erase.mark_nonneg p (z+v); positivity)
  refine (norm_sub_le _ _).trans_eq ?_
  rw [Complex.norm_of_nonneg (Erase.mark_nonneg p _),norm_one]

lemma row_uniform (hh : 0 < H) (hp : 0 < p) (ht : 0 ≤ T)
    (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) (z : ℕ) :
    ‖row H p a z‖ ≤ (2 + (p:ℝ)/H)*T := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  apply (row_majorant hh ha p z).trans
  rw [← sum_mul, sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  have hle := mul_le_mul_of_nonneg_right
    (add_le_add_left (mark_total hp H z) (H:ℝ)) ht
  apply hle.trans
  exact le_of_eq (by field_simp; ring)

lemma row_first (hh : 0 < H) (hp : 0 < p) (ha : ∀ v ∈ range H, ‖a v‖ ≤ T) :
    ∑ z ∈ range p, ‖row H p a z‖ ≤ (p:ℝ)*(2*T) := by
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (H:ℝ))
  rw [sum_mul]
  apply (sum_le_sum fun z _ => row_majorant hh ha p z).trans
  rw [sum_comm]
  simp only [← sum_mul, sum_add_distrib, Erase.sum_mark hp, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

lemma gap_expansion (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty) (n : ℕ) :
    (gap P n : ℂ) =
      ∑ p ∈ P, (weight P p:ℂ) * ((Erase.mark p n:ℂ)-1) := by
  have he (p : ℕ) (h : p ∈ P) :
      weight P p * Erase.mark p n = (mass P)⁻¹ * hit p n := by
    have hpos := (hp p h).pos
    simp only [weight, Erase.mark, hit]
    split
    · field_simp
    · simp
  have hr : (gap P n : ℝ) = ∑ p ∈ P, weight P p * (Erase.mark p n - 1) := by
    simp only [mul_sub,mul_one,sum_sub_distrib,sum_weight hp hs,gap]
    rw [sum_congr rfl he,← mul_sum]
    rfl
  exact_mod_cast hr

/-- An upper bound for the cost of changing one residue after averaging
over H positions. -/
def RowSize (P : Finset ℕ) (H : ℕ) (α : ℝ) : Prop :=
  ∀ p ∈ P, weight P p * (2 + (p:ℝ) / H) ≤ α

lemma rowSize_of_reciprocals (hp : ∀ p ∈ P, Nat.Prime p)
    (ha : ∀ p ∈ P, (2/(p:ℝ) + 1/(H:ℝ)) / mass P ≤ α) :
    RowSize P H α := by
  intro p h
  have hh := (hp p h).pos
  apply le_trans _ (ha p h)
  unfold weight
  simp only [div_eq_mul_inv,mul_inv_rev,one_mul,mul_add]
  have he : (mass P)⁻¹ * (p:ℝ)⁻¹ * ((p:ℝ) * (H:ℝ)⁻¹) = (mass P)⁻¹ * (H:ℝ)⁻¹ := by
    rw [mul_assoc, ← mul_assoc (p:ℝ)⁻¹, inv_mul_cancel₀ (by positivity), one_mul]
  rw [he]
  exact le_of_eq (by ring)

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Price for a dictionary of cardinality d and a clipped coefficient of size T. -/
def rowPrice (d : ℕ) (α T t : ℝ) := 2*Real.log (4*(d:ℝ))/t + 4*t*α*T^2

/-- Maximal unnormalized sum over a whole sliding block. -/
theorem gap_max (hh : 0 < H) (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (A : D → Word) (ha : ∀ d, ∀ v ∈ range H, ‖A d v‖ ≤ T) :
    periodMean (modulus P) (fun z =>
      maximum (fun d => ∑ v ∈ range H, (gap P (z+v):ℂ) * A d v)) ≤
      H * rowPrice (Fintype.card D) α T t := by
  let F (d : D) (p z : ℕ) := (weight P p:ℂ) * row H p (A d) z
  have hf (d p z) : ‖F d p z‖ = weight P p * ‖row H p (A d) z‖ := by
    unfold F
    rw [norm_mul,Complex.norm_of_nonneg (weight_nonneg _ _)]
  have hb (d : D) (p : ℕ) (h : p ∈ P) (z : ℕ) : ‖F d p z‖ ≤ α*T := by
    rw [hf]
    refine (mul_le_mul_of_nonneg_left (row_uniform hh (hp p h).pos hT (ha d) z)
      (weight_nonneg _ _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hsize p h) hT
  have hm (d : D) (p : ℕ) (h : p ∈ P) :
      ∑ z ∈ range p, ‖F d p z‖ ≤ (p:ℝ) * (weight P p * (2*T)) := by
    simp only [hf, ← mul_sum]
    rw [mul_left_comm (p:ℝ)]
    exact mul_le_mul_of_nonneg_left (row_first hh (hp p h).pos (ha d)) (weight_nonneg _ _)
  have hx := maximal (b := fun p => weight P p * (2*T)) hp (mul_nonneg hα hT) ht ht' F
    (fun d p _ z => by simp only [F,row_mod])
    (fun d p h => by simp only [F, ← mul_sum, row_sum H (hp p h).pos, mul_zero]) hb hm
  rw [← sum_mul,sum_weight hp hs,one_mul] at hx
  have he (z : ℕ) (d : D) : ∑ p ∈ P, F d p z =
      (∑ v ∈ range H, (gap P (z+v):ℂ) * A d v) / (H:ℂ) := by
    simp only [F,row, gap_expansion hp hs, mul_div_assoc', mul_sum, ← sum_div]
    rw [sum_comm]
    simp only [sum_mul,mul_assoc]
  simp_rw [he, Erase.maximum_div_nat] at hx
  rw [← sum_div, div_right_comm] at hx
  rw [periodMean,rowPrice,mul_comm (H:ℝ)]
  apply (div_le_iff₀ (by positivity : 0 < (H:ℝ))).mp
  exact hx.trans_eq (by ring)

end Chowla.Gram
