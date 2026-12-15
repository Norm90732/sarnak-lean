module

public import Chowla.Gram.Core
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Application of the Gram bound with finite arbitrary positive weights -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {α ι : Type*} {S : Finset α} {μ : α → ℝ}

/-- A finite sesquilinear pairing, linear in the first variable. -/
def pair (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) : ℂ :=
  ∑ n ∈ S, (μ n : ℂ) * a n * conj (b n)

lemma pair_symm (S : Finset α) (μ : α → ℝ) (a b : α → ℂ) :
    pair S μ a b = conj (pair S μ b a) := by
  simp only [pair, map_sum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  exact sum_congr rfl fun n _ => by ring

lemma norm_pair_self (hμ : ∀ n ∈ S, 0 ≤ μ n) (a : α → ℂ) :
    ‖pair S μ a a‖ = ∑ n ∈ S, μ n * ‖a n‖^2 := by
  have he : pair S μ a a = ((∑ n ∈ S, μ n * ‖a n‖^2 : ℝ) : ℂ) := by
    rw [pair, Complex.ofReal_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rw [he, Complex.norm_of_nonneg (sum_nonneg fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))]

lemma pair_sq (hμ : ∀ n ∈ S, 0 ≤ μ n) (a b : α → ℂ) :
    ‖pair S μ a b‖^2 ≤ ‖pair S μ b b‖ * ‖pair S μ a a‖ := by
  rw [norm_pair_self hμ, norm_pair_self hμ, pair]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _))
    (fun n hn => mul_nonneg (hμ n hn) (sq_nonneg _)) ?_
  intro n hn
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hμ n hn)]
  exact le_of_eq (by ring)

private lemma pair_sum (s : Finset ι) (c : ι → ℂ) (a : ι → α → ℂ) (b : α → ℂ) :
    pair S μ (fun n => ∑ i ∈ s, c i * a i n) b =
      ∑ i ∈ s, c i * pair S μ (a i) b := by
  simp only [pair, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

variable {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

/-- Synthesis for finite weights, valid even if some weights vanish. -/
theorem pair_bessel (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ} {a : ι → α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, w i * ‖pair S μ (a i) (a i)‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖pair S μ (a i) (a j)‖ ≤ δ) :
    (∑ i ∈ s, w i * ‖pair S μ f (a i)‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  have he (i : ι) : ‖pair S μ f (a i)‖ = ‖pair S μ (a i) f‖ := by
    rw [pair_symm, Complex.norm_conj]
  simp_rw [he]
  refine bessel (G := fun i j => pair S μ (a i) (a j)) hw hδ hF hU hd ho ?_
  intro c
  let v := fun n => ∑ i ∈ s, c i * a i n
  have hexp : pair S μ v v = ∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * pair S μ (a i) (a j) := by
    rw [show pair S μ v v = _ from pair_sum s c a v]
    refine sum_congr rfl fun i _ => ?_
    rw [pair_symm, show pair S μ v (a i) = _ from pair_sum s c a (a i), map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, ← pair_symm, mul_assoc]
  rw [← pair_sum, ← hexp]
  refine (pair_sq hμ v f).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rwa [norm_pair_self hμ]

/-- A normalized test class can vary with the index. -/
theorem control_of_pair {Good : ι → Prop} {Valid : ι → (α → ℂ) → Prop}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hF : 0 ≤ F) (hU : 0 ≤ U) (hμ : ∀ n ∈ S, 0 ≤ μ n)
    {f : α → ℂ}
    (hf : (∑ n ∈ S, μ n * ‖f n‖^2) ≤ F)
    (hd : ∀ i ∈ s, ∀ a, Valid i a → w i * ‖pair S μ a a‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a b, Valid i a → Valid j b → ‖pair S μ a b‖ ≤ δ)
    (hwit : ∀ i ∈ s, ∃ a, Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖)) :
    Control s w ε (F * (U + δ * ∑ i ∈ s, w i)) Good := by
  classical
  have hall (i : ι) : ∃ a, i ∈ s → Valid i a ∧ (¬Good i → ε ≤ ‖pair S μ f a‖) := by
    by_cases h : i ∈ s
    · obtain ⟨a,ha⟩ := hwit i h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose a ha using hall
  exact ⟨fun i => ‖pair S μ f (a i)‖, fun i hi => (ha i hi).2,
    pair_bessel hw hδ hF hU hμ hf (fun i hi => hd i hi _ (ha i hi).1)
      (fun i hi j hj h => ho i hi j hj h _ _ (ha i hi).1 (ha j hj).1)⟩

end Chowla.Gram
