module

public import Chowla.Levels.Harmonic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-! # The two elementary norm bounds of §A.17

If the support ratio is at most D, its harmonic mass on multiples of d
is at most D/d by counting the quotients up to D times the minimum.
With D = 64 and the second reciprocal mass at least two this already
gives the constant ten at level zero. At the initial level D = 16
gives the required norm bound four.
-/

@[expose] public section
noncomputable section
open Function

namespace Chowla.Levels
open Band

/-- A finite set of positive integers of multiplicative diameter at most D. -/
structure Window (S : Finset ℕ) (D : ℕ) : Prop where
  positive : ∀ n ∈ S, 0 < n
  ratio : ∀ n ∈ S, ∀ m ∈ S, n ≤ D * m

namespace Window
variable {S : Finset ℕ} {D : ℕ} (h : Window S D)
include h

/-- A harmonic estimate with any positive modulus. -/
theorem multiples {d : ℕ} (hd : 0 < d) :
    ∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ) ≤ (D : ℝ) / (d : ℝ) := by
  let T := S.filter (fun n => d ∣ n)
  have heq : (∑ n ∈ S, (if d ∣ n then (1:ℝ) else 0) / (n : ℝ)) =
      ∑ n ∈ T, 1 / (n : ℝ) := by simp [T, Finset.sum_filter, ite_div]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [T, hS]
    positivity
  let m := S.min' hS
  have hm : m ∈ S := S.min'_mem _
  have hmpos := h.positive m hm
  have hcard : T.card ≤ D * m / d := by
    have hsub : Set.MapsTo (fun n : ℕ => n / d) (T : Set ℕ)
        (Finset.Icc 1 (D * m / d)) := by
      intro n hn
      obtain ⟨hn',hdn⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (h.positive n hn') hdn) hd,
        Nat.div_le_div_right (h.ratio n hn' m hm)⟩
    have hinj : Set.InjOn (fun n : ℕ => n / d) (T : Set ℕ) := by
      intro n hn n' hn' he
      have hh := congrArg (fun m : ℕ => d*m) he
      change d * (n / d) = d * (n' / d) at hh
      rwa [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2,
        Nat.mul_div_cancel' (Finset.mem_filter.mp hn').2] at hh
    simpa using Finset.card_le_card_of_injOn (fun n : ℕ => n / d) hsub hinj
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hmpos
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  calc
    _ ≤ ∑ _n ∈ T, 1 / (m:ℝ) := by
      refine Finset.sum_le_sum fun n hn => one_div_le_one_div_of_le hm' ?_
      exact_mod_cast S.min'_le n (Finset.mem_filter.mp hn).1
    _ = (T.card : ℝ) / (m:ℝ) := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      rw [div_le_div_iff₀ hm' hd']
      exact_mod_cast (Nat.le_div_iff_mul_le hd).mp hcard

theorem harmonic : ∑ n ∈ S, 1 / (n:ℝ) ≤ (D:ℝ) := by
  simpa using h.multiples (d := 1) Nat.one_pos

private theorem pair_marks {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) :
    (∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) * (if q ∣ n then (1:ℝ) else 0) / (n:ℝ)) ≤
      (D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
        (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0) := by
  by_cases hne : p = q
  · subst q
    have hpos : 0 ≤ (D:ℝ) * (1 / (p:ℝ)) * (1 / (p:ℝ)) := by positivity
    calc
      _ = ∑ n ∈ S, (if p ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        split <;> simp
      _ ≤ (D:ℝ) / (p:ℝ) := h.multiples hp.pos
      _ ≤ _ := by
        simp only [ite_true, mul_one_div] at hpos ⊢
        exact le_add_of_nonneg_left hpos
  · have hc := (Nat.coprime_primes hp hq).2 hne
    calc
      _ = ∑ n ∈ S, (if p*q ∣ n then (1:ℝ) else 0) / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hiff : p*q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun hh => ⟨(dvd_mul_right _ _).trans hh, (dvd_mul_left _ _).trans hh⟩,
            fun hh => hc.mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
        by_cases hp' : p ∣ n <;> by_cases hq' : q ∣ n <;> simp [hiff, hp', hq']
      _ ≤ (D:ℝ) / ((p*q:ℕ):ℝ) := h.multiples (Nat.mul_pos hp.pos hq.pos)
      _ = _ := by simp only [Nat.cast_mul, div_mul_eq_div_div, ite_eq_right hne, add_zero, mul_one_div]

/-- Both prime-square coincidences and distinct-prime terms are included. -/
theorem second_moment {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤
      (mass Q)⁻¹ ^ 2 * ((D:ℝ) * mass Q * mass Q + (D:ℝ) * mass Q) := by
  let f (p n : ℕ) := if p ∣ n then (1:ℝ) else 0
  have hexp (n : ℕ) : mark Q n ^ 2 / (n:ℝ) =
      (mass Q)⁻¹ ^ 2 * (∑ p ∈ Q, ∑ q ∈ Q, f p n * f q n / (n:ℝ)) := by
    unfold mark f
    rw [mul_pow, sq (∑ p ∈ Q, _), Finset.sum_mul_sum, mul_div_assoc]
    simp only [Finset.sum_div]
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  calc
    _ = ∑ p ∈ Q, ∑ q ∈ Q, ∑ n ∈ S, f p n * f q n / (n:ℝ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
    _ ≤ ∑ p ∈ Q, ∑ q ∈ Q, ((D:ℝ) * (1 / (p:ℝ)) * (1 / (q:ℝ)) +
          (if p = q then (D:ℝ) * (1 / (p:ℝ)) else 0)) := by
      exact Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum fun q hq' => h.pair_marks (hq p hp) (hq q hq')
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      congr 1
      · unfold mass
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
      · unfold mass
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem mark_sq_le {Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q) :
    ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) ≤ (D:ℝ) * (3/2) := by
  have hpos : 0 < mass Q := by linarith
  refine le_trans (h.second_moment hq) ?_
  rw [inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ (D:ℝ) * mass Q by positivity)]

end Window

namespace Harmonic

/-- A positive finite window can be used for all sums involving this test. -/
def Supported (a : ℕ → ℂ) (D : ℕ) : Prop :=
  ∃ S : Finset ℕ, Window S D ∧ ∀ n, n ∉ S → a n = 0

theorem finite_of_supported {a : ℕ → ℂ} {D : ℕ} (ha : Supported a D) :
    HasFiniteSupport a := by
  obtain ⟨S,_,hs⟩ := ha
  exact Set.Finite.subset S.finite_toSet fun n hn => by_contra fun hu => hn (hs n hu)

theorem size_eq_sum {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    size a ^ 2 = ∑ n ∈ S, term a a n := by
  rw [size_sq, cross]
  exact tsum_eq_sum fun n hn => by simp [term, ha n hn]

theorem size_le_four {a : ℕ → ℂ} (ha : Supported a 16) (hu : ∀ n, ‖a n‖ ≤ 1) :
    size a ≤ 4 := by
  obtain ⟨S,h,hs⟩ := ha
  have he : size a ^ 2 ≤ 16 := by
    rw [size_eq_sum hs]
    refine le_trans (Finset.sum_le_sum (g := fun n : ℕ => 1 / (n:ℝ)) ?_) ?_
    · intro n _
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) (hu n)) (Nat.cast_nonneg _)
    · simpa using h.harmonic
  nlinarith

/-- Harmonic Cauchy–Schwarz on any finite support of the second input. -/
theorem pairing_sq_le (f : ℕ → ℝ) {a : ℕ → ℂ} {S : Finset ℕ} (ha : ∀ n, n ∉ S → a n = 0) :
    pairing f a ^ 2 ≤ (∑ n ∈ S, f n ^ 2 / (n:ℝ)) * size a ^ 2 := by
  rw [pairing, tsum_eq_sum (s := S) (fun n hn => by simp [ha n hn]), size_eq_sum ha]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
    (fun n _ => term_nonneg _ n) ?_
  intro n _
  rw [term, div_pow, mul_pow, div_mul_div_comm, sq (n:ℝ)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [sq (a n).re]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_self_nonneg _)) (sq_nonneg _)

/-- The endpoint estimate at level zero on support radius at most three. -/
theorem low {P Q : Finset ℕ} (hq : ∀ q ∈ Q, Nat.Prime q) (hm : 2 ≤ mass Q)
    {a : ℕ → ℂ} (ha : Supported a 64) :
    pairing (F P (mark Q) 0) a ≤ 10 * size a := by
  obtain ⟨S,h,hs⟩ := ha
  have h₁ (n : ℕ) (hn : n ∈ S) : L n ^ 2 = 1 := by
    rw [L, ArithmeticFunction.liouville_apply (h.positive n hn).ne']
    push_cast
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have he : (∑ n ∈ S, F P (mark Q) 0 n ^ 2 / (n:ℝ)) ≤ 100 := by
    calc
      _ = ∑ n ∈ S, mark Q n ^ 2 / (n:ℝ) := by
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [F_zero, mul_pow, h₁ n hn, one_mul]
      _ ≤ _ := by
        have h₂ := h.mark_sq_le hq hm
        norm_num at h₂
        linarith
  have hh := (pairing_sq_le (F P (mark Q) 0) hs).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  by_contra! hb
  have hpos : 0 ≤ 10 * size a := mul_nonneg (by norm_num) (size_nonneg _)
  nlinarith only [hh, mul_pos (sub_pos.mpr hb) (add_pos_of_pos_of_nonneg (hpos.trans_lt hb) hpos)]

end Harmonic
end Chowla.Levels

