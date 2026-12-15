module

public import Chowla.Raising.Lowering

/-! # The marked upper bound for the norm of the lowered word -/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

/-- Pointwise squared modulus regarded as a complex test. -/
def squares (c : Word) : Word := fun n => ((‖c n‖ ^ 2 : ℝ) : ℂ)

lemma squares_finite {c : Word} (hc : HasFiniteSupport c) : HasFiniteSupport (squares c) :=
  Set.Finite.subset hc (fun n hn h => hn (by simp [squares, h]))

lemma ip_squares (c : Word) : ip 1 (squares c) = ((size c ^ 2 : ℝ) : ℂ) := by
  rw [← ip_self]
  exact tsum_congr fun n => by simp [squares, Complex.mul_conj']

lemma term_sq (a : Word) (n : ℕ) : term a a n = ‖a n‖ ^ 2 / n := by
  rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]

namespace Stage.Valid

variable {S : Stage} {c : Word}

lemma lower_jensen_point (h : S.Valid) (c : Word) (n : ℕ) :
    term (U S.P c) (U S.P c) n ≤
    ∑ p : S.P, S.w p * term (dilate p.val c) (dilate p.val c) n := by
  simp only [term_sq, S.lower_point, norm_neg, ← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have hv := norm_cav_le_avg S.w_nonneg (fun p => c (p.val*n))
  exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans
    (sq_mean_le_mean_sq S.w_nonneg h.weight_sum (fun p => ‖c (p.val*n)‖))

lemma lower_jensen (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ avg S.w (fun p => size (dilate p.val c) ^ 2) := by
  have hs : ∀ p ∈ (univ : Finset S.P), Summable (fun n =>
      S.w p * term (dilate p.val c) (dilate p.val c) n) :=
    fun p _ => (summable_term (dilate_finite (h.prime _ p.property).pos hc) _).mul_left _
  simp only [size_sq, cross, avg, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact (summable_term (finite_U h.prime hc) _).tsum_le_tsum
    (h.lower_jensen_point c) (summable_sum hs)

lemma marked_squares (h : S.Valid) (hc : HasFiniteSupport c) :
    ip (fun n => (mark S.P n:ℂ)) (squares c) =
      (avg S.w (fun p => size (dilate p.val c) ^ 2) : ℂ) := by
  have he : (fun n => (mark S.P n:ℂ)) = transport S.P (-1) := by
    funext n
    rw [mark, transport, Complex.ofReal_mul, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hd : p ∣ n <;> simp [hd]
  have hfin (i : S.P) : HasFiniteSupport (-dilate i.val (squares c)) :=
    (dilate_finite (h.prime _ i.property).pos (squares_finite hc)).neg
  rw [he, ip_transport h.prime (squares_finite hc), S.lower_cav,
    ip_cav_right (b := fun i : S.P => -dilate i.val (squares c)) S.w _ hfin, ← cav_ofReal]
  refine cav_congr fun i => ?_
  rw [ip_neg_neg]
  exact ip_squares (dilate i.val c)

/-- Jensen followed by substitution. The extra term is a single pairing of
the centered mark against the squared word. -/
lemma lower_size_bound (h : S.Valid) (hc : HasFiniteSupport c) :
    size (U S.P c) ^ 2 ≤ size c ^ 2 +
      ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares c)‖ := by
  have he := ip_mark_diff (f := (1 : Word)) S.P (squares_finite hc)
  simp only [Pi.one_apply, one_mul] at he
  rw [he, h.marked_squares hc, ip_squares, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (h.lower_jensen hc).trans (sub_le_iff_le_add'.mp (le_abs_self _))

end Stage.Valid
end Chowla.Raise

