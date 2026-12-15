module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A weighted Gram bound with simultaneous selection

Only the finite Cauchy inequality for linear combinations is required.
This applies to harmonic sums and to weighted laws, including degenerate
pairings. A failed uniform estimate supplies a single violating vector.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {U δ F ε : ℝ}

private lemma weighted_sq (hw : ∀ i ∈ s, 0 ≤ w i) (e : ι → ℝ) :
    (∑ i ∈ s, w i * e i)^2 ≤ (∑ i ∈ s, w i) * (∑ i ∈ s, w i * e i ^ 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul s hw
    (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)) ?_
  intro i _
  exact le_of_eq (by ring)

private lemma quadratic_bound {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (e : ι → ℝ) (c : ι → ℂ) (hc : ∀ i ∈ s, ‖c i‖ = w i * e i) :
    ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖ ≤
      (U + δ * ∑ i ∈ s, w i) * ∑ i ∈ s, w i * e i ^ 2 := by
  classical
  have hterm (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      ‖c i * conj (c j) * G i j‖ ≤
        (if i = j then U * (w i * e i^2) else 0) + δ * (‖c i‖ * ‖c j‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    by_cases he : i = j
    · subst j
      rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right (by positivity))
      rw [hc i hi]
      calc
        _ = w i * ‖G i i‖ * (w i * e i ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hd i hi)
          (mul_nonneg (hw i hi) (sq_nonneg _))
    · rw [ite_eq_right he, zero_add, mul_comm δ]
      exact mul_le_mul_of_nonneg_left (ho i hi j hj he) (by positivity)
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ s, ((if i = j then U * (w i * e i^2) else 0) +
        δ * (‖c i‖ * ‖c j‖)) :=
      (norm_sum_le _ _).trans <| sum_le_sum fun i hi =>
        (norm_sum_le _ _).trans <| sum_le_sum (hterm i hi)
    _ = U * (∑ i ∈ s, w i * e i ^ 2) + δ * (∑ i ∈ s, w i * e i)^2 := by
      simp only [sum_add_distrib]
      congr 1
      · rw [mul_sum]
        exact sum_congr rfl fun i hi => by simp [hi]
      · rw [← sum_congr rfl hc, sq, sum_mul_sum]
        simp only [mul_sum]
    _ ≤ _ := by
      rw [add_mul, mul_assoc δ]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (weighted_sq hw e) hδ)

/-- The weighted Bessel estimate. Diagonal entries may grow like the
reciprocal of the corresponding individual weight. -/
theorem bessel {g : ι → ℂ} {G : ι → ι → ℂ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hF : 0 ≤ F) (hU : 0 ≤ U)
    (hd : ∀ i ∈ s, w i * ‖G i i‖ ≤ U)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ‖G i j‖ ≤ δ)
    (hs : ∀ c : ι → ℂ, ‖∑ i ∈ s, c i * g i‖ ^ 2 ≤
      F * ‖∑ i ∈ s, ∑ j ∈ s, c i * conj (c j) * G i j‖) :
    (∑ i ∈ s, w i * ‖g i‖ ^ 2) ≤ F * (U + δ * ∑ i ∈ s, w i) := by
  let c : ι → ℂ := fun i => w i * conj (g i)
  have hnorm (i) (hi : i ∈ s) : ‖c i‖ = w i * ‖g i‖ := by
    unfold c
    rw [norm_mul, Complex.norm_conj, Complex.norm_of_nonneg (hw i hi)]
  let A := ∑ i ∈ s, w i * ‖g i‖^2
  have ha : 0 ≤ A := sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hsum : ∑ i ∈ s, c i * g i = (A:ℂ) := by
    unfold A
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold c
    rw [mul_assoc, mul_comm (conj _), Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hq := quadratic_bound hw hδ hd ho (fun i => ‖g i‖) c hnorm
  have hb := (hs c).trans (mul_le_mul_of_nonneg_left hq hF)
  rw [hsum, Complex.norm_of_nonneg ha, ← mul_assoc F] at hb
  rcases ha.eq_or_lt with hz|hz
  · rw [show (∑ i ∈ s, w i * ‖g i‖^2) = 0 from hz.symm]
    exact mul_nonneg hF (add_nonneg hU (mul_nonneg hδ (sum_nonneg hw)))
  · rw [sq A] at hb
    exact le_of_mul_le_mul_right hb hz

/-- A witness to a small exceptional set, usable without assuming suprema
are attained. -/
def Control (s : Finset ι) (w : ι → ℝ) (ε B : ℝ) (Good : ι → Prop) : Prop :=
  ∃ e : ι → ℝ, (∀ i ∈ s, ¬Good i → ε ≤ e i) ∧ (∑ i ∈ s, w i * e i^2) ≤ B

/-- Select one index where four uniform statements hold simultaneously. -/
theorem select_four {P Q R T : ι → Prop} {B : ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hε : 0 ≤ ε)
    (hP : Control s w ε B P) (hQ : Control s w ε B Q)
    (hR : Control s w ε B R) (hT : Control s w ε B T)
    (h : 4 * B < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, P i ∧ Q i ∧ R i ∧ T i := by
  obtain ⟨p,hp,hp'⟩ := hP
  obtain ⟨q,hq,hq'⟩ := hQ
  obtain ⟨r,hr,hr'⟩ := hR
  obtain ⟨t,ht,ht'⟩ := hT
  by_contra hn
  have he (i) (hi : i ∈ s) :
      ε^2 ≤ p i^2 + q i^2 + r i^2 + t i^2 := by
    have a : ¬(P i ∧ Q i ∧ R i ∧ T i) := fun hh => hn ⟨i,hi,hh⟩
    rw [not_and_or, not_and_or, not_and_or] at a
    rcases a with h|h|h|h
    · linarith only [pow_le_pow_left₀ hε (hp i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hq i hi h) 2, sq_nonneg (p i),
        sq_nonneg (r i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (hr i hi h) 2, sq_nonneg (q i),
        sq_nonneg (p i), sq_nonneg (t i)]
    · linarith only [pow_le_pow_left₀ hε (ht i hi h) 2, sq_nonneg (q i),
        sq_nonneg (r i), sq_nonneg (p i)]
  have hb := sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he i hi) (hw i hi))
  simp only [mul_add, sum_add_distrib, ← sum_mul] at hb
  linarith only [hb,hp',hq',hr',ht',h]

end Chowla.Gram
