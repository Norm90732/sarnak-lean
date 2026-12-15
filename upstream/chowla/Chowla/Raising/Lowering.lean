module

public import Chowla.Raising.Adjoint

/-! # Prime sums, the harmonic off-diagonal identity, and its diagonal error -/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma dilate_finite {p : ℕ} (hp : 0 < p) {a : Word} (ha : HasFiniteSupport a) :
    HasFiniteSupport (dilate p a) := by
  have hh := ha.fun_comp_of_injective (show Injective (fun n => p*n) from
    fun _ _ he => Nat.mul_left_cancel hp he)
  exact hh

lemma ip_neg_neg (a b : Word) : ip (-a) (-b) = ip a b := by
  simp [ip]

namespace Stage

variable (S : Stage)

/-- The negative prime restriction written as a finite mixture. -/
lemma lower_cav (a : Word) :
    U S.P a = fun n => cav S.w (fun p => (-dilate p.val a) n) := by
  funext n
  rw [U_eq, cav, ← sum_coe_sort S.P (fun p => weight S.P p • a (p*n))]
  simp only [w, Complex.real_smul, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

lemma lower_point (a : Word) (n : ℕ) :
    U S.P a n = -cav S.w (fun p => a (p.val*n)) := by
  simp only [S.lower_cav, cav, Pi.neg_apply, dilate, mul_neg, sum_neg_distrib]

/-- Sum of the actual off-diagonal row pairings in harmonic weights. -/
def off (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i =>
    if i = j then 0 else ip (lifted i.val a) (lifted j.val a)

variable {S} {a : Word} {K r : ℝ}

namespace Valid

lemma weight_mul (h : S.Valid) (p : S.P) :
    S.w p * p.val = (mass S.P)⁻¹ := by
  have hp : (p.val:ℝ) ≠ 0 := by exact_mod_cast (h.prime _ p.property).ne_zero
  rw [w, weight, one_div, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hp, mul_one]

lemma transport_eq (h : S.Valid) (a : Word) (n : ℕ) :
    transport S.P a n = cav S.w (fun p => lifted p.val a n) := by
  rw [transport, ← sum_coe_sort S.P (fun p =>
    if p ∣ n then -(mass S.P:ℂ)⁻¹ * a (n/p) else 0)]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n
  · have he := congrArg Complex.ofReal (h.weight_mul p)
    push_cast at he
    simp only [lifted, ite_eq_left hd, ← mul_assoc, mul_neg, he]
  simp [lifted, hd]

lemma mark_eq (h : S.Valid) (n : ℕ) :
    mark S.P n = avg S.w (fun p => if p.val ∣ n then (p.val:ℝ) else 0) := by
  rw [mark, ← sum_coe_sort S.P (fun p => if p ∣ n then (1:ℝ) else 0), mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hd : p.val ∣ n <;> simp [hd, h.weight_mul]

lemma lifted_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (p : S.P) (n : ℕ) :
    ‖lifted p.val a n‖ ≤ 2 * S.B * K := by
  have hk : 0 ≤ K := (norm_nonneg _).trans (hb n)
  by_cases hd : p.val ∣ n
  · rw [lifted, ite_eq_left hd, norm_mul, norm_neg, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h.prime_le p.property) (hb _) (norm_nonneg _) (by positivity)
  rw [lifted, ite_eq_right hd, norm_zero]
  positivity

lemma transport_bound (h : S.Valid) (hb : ∀ n, ‖a n‖ ≤ K) (n : ℕ) :
    ‖transport S.P a n‖ ≤ 2 * S.B * K := by
  rw [h.transport_eq]
  exact norm_cav_le S.w_nonneg h.weight_sum (fun p => h.lifted_bound hb p n)

lemma mark_bound (h : S.Valid) (n : ℕ) : ‖(mark S.P n:ℂ) - 1‖ ≤ 3 * S.B := by
  have hm : mark S.P n ≤ 2 * S.B := by
    rw [h.mark_eq]
    refine avg_le S.w_nonneg h.weight_sum fun p => ?_
    split
    · exact_mod_cast h.prime_le p.property
    positivity
  have hm₀ : 0 ≤ mark S.P n := by
    rw [h.mark_eq]
    exact avg_nonneg S.w_nonneg fun p => ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast h.base
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm₀]
  linarith

lemma size_lower (h : S.Valid) (ha : HasFiniteSupport a) :
    ((size (U S.P a) ^ 2 : ℝ) : ℂ) =
      cav S.w fun j => cav S.w fun i => ip (dilate j.val a) (dilate i.val a) := by
  have hf (i : S.P) : HasFiniteSupport (-dilate i.val a) :=
    (dilate_finite (h.prime _ i.property).pos ha).neg
  calc
    _ = ip (U S.P a) (U S.P a) := (ip_self _).symm
    _ = cav S.w fun j => ip (-dilate j.val a) (U S.P a) := by
      rw [← ip_cav_left S.w (fun j => -dilate j.val a) (finite_U h.prime ha), S.lower_cav]
    _ = _ := by
      refine cav_congr fun j => ?_
      rw [S.lower_cav, ip_cav_right (b := fun i : S.P => -dilate i.val a) S.w _ hf]
      exact cav_congr fun _ => ip_neg_neg _ _

lemma lifted_cover (h : S.Valid) (ha : InWindow S.X r a) (i : S.P) :
    InWindow S.Y (r+S.ξ) (lifted i.val a) :=
  lifted_window h.width (h.edge.range _ i.property).1 (h.edge.range _ i.property).2 ha

end Valid

lemma Frame.off_error (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ 2 / S.P.card * (64 * K^2) := by
  rw [f.size_lower ha.finite, off, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun j => ?_
  rw [← cav_sub]
  refine (norm_cav_le_avg S.w_nonneg _).trans ?_
  refine le_trans (b := avg S.w (fun i => if i = j then 64 * K^2 else 0)) ?_ ?_
  · refine avg_mono S.w_nonneg fun i => ?_
    by_cases hij : i = j
    · subst i
      simp only [ite_true, zero_sub, norm_neg]
      exact diagonal_bound (f.prime _ j.property).pos f.center f.hi ha hb
    · have hc := f.geo.hcop i j hij
      simp only [ite_eq_right hij,
        ip_lifted (f.prime _ i.property).pos (f.prime _ j.property).pos hc, sub_self, norm_zero,
        le_refl]
  · simpa [avg, mul_ite] using
      mul_le_mul_of_nonneg_right (f.weight_max j) (by positivity : 0 ≤ 64 * K^2)

end Stage
end Chowla.Raise

