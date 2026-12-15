module

public import Chowla.Ladder.Moments

/-! # Inserting the two marks at the first length

Only the cardinalities and reciprocal masses enter the error bound.
No uniform asymptotic error in counting arithmetic progressions is needed.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {P Q : Finset ℕ} {N d : ℕ}

theorem count_multiples (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d = (↑(N/d):ℝ) := by
  let V := Finset.Icc 1 (N/d)
  have him : (Finset.Icc 1 N).filter (fun n => d ∣ n) = V.image (fun i => d*i) := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc,Finset.mem_image]
    constructor
    · rintro ⟨⟨hl,hu⟩,hdn⟩
      refine ⟨n/d,Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hdn) hd,
        Nat.div_le_div_right hu⟩,Nat.mul_div_cancel' hdn⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hi
      rw [mul_comm]
      exact ⟨⟨Nat.mul_pos hl hd,(Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_left _ _⟩
  have hinj : Function.Injective (fun i : ℕ => d*i) :=
    fun _ _ h => Nat.mul_left_cancel hd h
  unfold multiples
  rw [← Finset.sum_filter,him,Finset.sum_image hinj.injOn]
  simp [V]

theorem count_le (N : ℕ) (hd : 0 < d) :
    multiples (Finset.Icc 1 N) (fun _ => 1) d ≤ (N:ℝ)/d := by
  rw [count_multiples N hd, le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  exact_mod_cast Nat.div_mul_le_self N d

theorem count_ge (N : ℕ) (hd : 0 < d) :
    (N:ℝ)/d - 1 ≤ multiples (Finset.Icc 1 N) (fun _ => 1) d := by
  rw [count_multiples N hd, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < (d:ℝ))]
  have h : N < N/d*d + d := Nat.lt_div_mul_add hd
  rw [add_mul,one_mul]
  exact_mod_cast h.le

theorem mark_sum_lower (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    (N:ℝ) - P.card / mass P ≤ ∑ n ∈ Finset.Icc 1 N, mark P n := by
  calc
    _ = (mass P)⁻¹ * ((N:ℝ)*mass P-P.card) := by field_simp
    _ = (mass P)⁻¹ * (∑ p ∈ P, ((N:ℝ)/p-1)) := by
      congr 1
      unfold mass
      rw [Finset.mul_sum,Finset.sum_sub_distrib]
      simp [div_eq_mul_inv]
    _ ≤ (mass P)⁻¹ * (∑ p ∈ P, multiples (Finset.Icc 1 N) (fun _ => 1) p) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun p h => count_ge N (hp p h).pos))
        (by positivity)
    _ = _ := by
      unfold multiples mark
      rw [Finset.sum_comm,Finset.mul_sum]

theorem mark_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (mark P n - 1)^2 ≤ ((N:ℝ)+2*P.card)/mass P := by
  have h := mark_sq_weighted (w := fun _ => 1) hp hm (Nat.cast_nonneg N)
    (fun p hp' => count_le N (hp p hp').pos)
    (fun p hp' q hq _ => count_le N (Nat.mul_pos (hp p hp').pos (hp q hq).pos))
  simp only [mul_one] at h
  have he (n : ℕ) : (mark P n - 1)^2 = mark P n ^ 2 - 2 * mark P n + 1 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  have hN : ∑ _ ∈ Finset.Icc 1 N, (1:ℝ) = N := by simp
  rw [hN,add_div,mul_div_assoc]
  linarith only [h,mark_sum_lower hp hm N]

variable {S : Finset ℕ} {X c : ℝ} {a : Word} {H : ℕ} {W : Waves}

/-- Harmonic mean-square deviation on the initial support. -/
theorem harmonic_variance (hp : ∀ p ∈ P, Nat.Prime p) (hm : 0 < mass P)
    (hx : 0 < X) (hc : (P.card:ℝ) ≤ X)
    (hs : ∀ n ∈ S, X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2) :
    ∑ n ∈ S, (mark P n - 1)^2/(n:ℝ) ≤ 8/mass P := by
  have hsub : S ⊆ Finset.Icc 1 ⌊X*2⌋₊ := by
    intro n hn
    have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp',Nat.le_floor (hs n hn).2⟩
  calc
    _ ≤ ∑ n ∈ S, (2/X) * (mark P n - 1)^2 := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hp' : (0:ℝ) < n := by linarith [(hs n hn).1]
      rw [← mul_one_div,mul_comm (2/X)]
      exact mul_le_mul_of_nonneg_left
        ((div_le_div_iff₀ hp' hx).mpr (by linarith [(hs n hn).1])) (sq_nonneg _)
    _ ≤ (2/X) * (((↑⌊X*2⌋₊:ℝ)+2*P.card)/mass P) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
          (mark_variance hp hm _)) (by positivity)
    _ ≤ _ := by
      have hfloor := Nat.floor_le (by positivity : 0 ≤ X*2)
      field_simp
      rw [mul_comm X 2] at hfloor
      linarith

theorem weighted_error {u v : ℕ → ℝ} {M : ℝ} (hc : 0 < c)
    (hu : ∑ n ∈ S, u n ^ 2 / (n:ℝ) ≤ 6)
    (hv : ∑ n ∈ S, v n ^ 2 / (n:ℝ) ≤ 8/M)
    (hm : 0 < M) (hb : 1000 ≤ M*c^2) :
    ∑ n ∈ S, |u n| * |v n| / (n:ℝ) ≤ c/4 := by
  have hs : (∑ n ∈ S, |u n| * |v n| / (n:ℝ)) ^ 2 ≤
      (∑ n ∈ S, u n ^ 2 / (n:ℝ)) * ∑ n ∈ S, v n ^ 2 / (n:ℝ) := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun _ _ => by positivity)
      (fun _ _ => by positivity) ?_
    intro n _
    rw [div_pow,mul_pow,sq_abs,sq_abs,div_mul_div_comm,sq (n:ℝ)]
  have h₁ := hs.trans (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num))
  have h₂ : 6 * (8/M) ≤ (c/4)^2 := by
    field_simp
    linarith
  nlinarith only [hc,h₁,h₂]

private theorem point_error (P Q : Finset ℕ) {n : ℕ} (hn : 0 < n) (ha : ‖a n‖ ≤ 1) :
    ‖plain n * conj (a n) / (n:ℂ) - fixed P Q n * conj (a n) / (n:ℂ)‖ ≤
      |mark P n - 1|/(n:ℝ) + |mark P n| * |mark Q n - 1|/(n:ℝ) := by
  have hL : ‖plain n‖ = 1 := by
    rw [plain,Complex.norm_real,Real.norm_eq_abs]
    nlinarith only [abs_nonneg (L n),sq_abs (L n),L_sq hn]
  have he : plain n - fixed P Q n =
      -plain n * (((mark P n - 1 + mark P n * (mark Q n - 1)):ℝ):ℂ) := by
    unfold plain fixed
    push_cast
    ring
  rw [← sub_div,← sub_mul,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast,
    he,norm_mul,norm_neg,hL,one_mul,Complex.norm_real,Real.norm_eq_abs,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  refine (mul_le_of_le_one_right (abs_nonneg _) ha).trans ?_
  simpa only [abs_mul] using abs_add_le (mark P n - 1) (mark P n * (mark Q n - 1))

/-- Quantitative cost of inserting both fixed marks. -/
theorem insertion_error (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hs : InWindow X 1 a) (ha : ∀ n, ‖a n‖ ≤ 1) :
    ‖ip plain a - ip (fixed P Q) a‖ ≤ c/2 := by
  classical
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  have hr (n : ℕ) (h : n ∈ T) : X ≤ (n:ℝ)*2 ∧ (n:ℝ) ≤ X*2 := by
    simpa using hs n ((ht n).mp h)
  have hw : Window T 4 := by
    constructor
    · intro n h
      have : 0 < (n:ℝ) := by linarith [(hr n h).1]
      exact_mod_cast this
    · intro n h m h'
      have : (n:ℝ) ≤ 4*m := by linarith [(hr n h).2,(hr m h').1]
      exact_mod_cast this
  have fip (f : Word) : ip f a = ∑ n ∈ T, f n * conj (a n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by by_contra h; exact hn ((ht n).mpr h)
    simp [hz]
  have hpm : 0 < mass P := by linarith
  have hqm : 0 < mass Q := by linarith
  have hfirst : ∑ n ∈ T, |mark P n - 1|/(n:ℝ) ≤ c/4 := by
    have hu : ∑ n ∈ T, (1:ℝ)^2 / (n:ℝ) ≤ 6 := by
      have hh := hw.harmonic
      norm_num at hh
      simpa only [one_pow] using
        ((show ∑ n ∈ T, 1/(n:ℝ) ≤ 4 by simpa using hh).trans (show (4:ℝ) ≤ 6 by norm_num))
    simpa using weighted_error (u := fun _ => 1) (v := fun n => mark P n - 1) hc hu
      (harmonic_variance hp hpm hx hp' hr) hpm h₁
  have hsecond : ∑ n ∈ T, |mark P n| * |mark Q n - 1|/(n:ℝ) ≤ c/4 := by
    have hu := hw.mark_sq_le hp hm
    norm_num at hu
    exact weighted_error (u := mark P) (v := fun n => mark Q n - 1) hc hu
      (harmonic_variance hq hqm hx hq' hr) hqm h₂
  rw [fip,fip,← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n h =>
    point_error P Q (hw.positive n h) (ha n)).trans
      (by rw [Finset.sum_add_distrib]; linarith))

/-- Transfer of a positive initial supremum. No maximizer is required. -/
theorem insert_marks (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hm : 2 ≤ mass P) (hn : 2 ≤ mass Q) (hx : 0 < X)
    (hp' : (P.card:ℝ) ≤ X) (hq' : (Q.card:ℝ) ≤ X)
    (hc : 0 < c) (h₁ : 1000 ≤ mass P*c^2) (h₂ : 1000 ≤ mass Q*c^2)
    (hH : 0 < H) (hstart : c ≤ best W plain X H 1) :
    c/2 ≤ best W (fixed P Q) X H 1 := by
  have ht : best W plain X H 1 ≤ best W (fixed P Q) X H 1 + c/2 := by
    apply best_le
    intro a ha hk
    have hb := insertion_error hp hq hm hn hx hp' hq' hc h₁ h₂ ha (hk.bound hH)
    have hr := (Complex.re_le_norm _).trans hb
    rw [Complex.sub_re] at hr
    linarith [ip_le_best (f := fixed P Q) hH ha hk]
  linarith

end Chowla.Ladder
