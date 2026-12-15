module

public import Chowla.Entropy.Incidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Explicit bounds on the extra marks and bin weight

For primes at most 2x, reciprocal sum at most one half and bin size
m at least two, the extra marks are bounded by 8x/m. This bound also
controls the second moment of the bin average of the extra marks.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
namespace Chowla.Entropy

variable {T : Type*}

private theorem one_sub_le_prod {a : T → ℝ}
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, a t ≤ 1) (S : Finset T) :
    1 - ∑ t ∈ S, a t ≤ ∏ t ∈ S, (1 - a t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S ht ih =>
    rw [sum_insert ht, prod_insert ht]
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hb t)))
    linarith [mul_nonneg (ha t) (sum_nonneg (s := S) fun j _ => ha j)]

/-- A uniform upper bound on the exclusion factor at any subset. -/
theorem exclusion_prod_le [Fintype T] {r : T → ℕ}
    (hp : ∀ t, (r t).Prime) (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2)
    (z : ℕ) (S : Finset T) :
    ∏ t ∈ S, exclusion (r t) z ≤ 2 := by
  have hp' (t : T) : (r t : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (hp t).one_lt.le)
  have hs := (sum_le_sum_of_subset_of_nonneg (s := S) (t := univ)
    (f := fun t => (r t : ℝ)⁻¹) (subset_univ S) (fun _ _ _ => by positivity)).trans hsum
  have hprod : 1/2 ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹) :=
    le_trans (by linarith : 1/2 ≤ 1 - ∑ t ∈ S, (r t : ℝ)⁻¹)
      (one_sub_le_prod (fun t => by positivity) hp' S)
  calc
    _ ≤ ∏ t ∈ S, (1 - (r t : ℝ)⁻¹)⁻¹ := by
      refine prod_le_prod₀ (fun t _ => exclusion_nonneg (hp t) z) fun t _ => ?_
      unfold exclusion
      split
      · exact inv_nonneg.mpr (sub_nonneg.mpr (hp' t))
      · exact le_rfl
    _ ≤ 2 := by
      rw [prod_inv_distrib, inv_le_iff_one_le_mul₀ (lt_of_lt_of_le (by norm_num) hprod)]
      linarith

variable [Fintype T] [DecidableEq T] {r : T → ℕ}

/-- A nonzero extra mark singles out a unique other prime divisor. -/
theorem extra_support {z : ℕ} {t : T} (h : extra r z t ≠ 0) :
    ∃ s, s ≠ t ∧ r s ∣ z ∧ ∀ u, u ≠ t → r u ∣ z → u = s := by
  unfold extra extraMark at h
  obtain ⟨s, hs, hne⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
  have hd : r s ∣ z := by
    by_contra hn
    exact hne (by simp [mark, hn])
  refine ⟨s, (mem_erase.mp hs).1, hd, fun u hut hu => ?_⟩
  by_contra hus
  have hmem := mem_erase.mpr ⟨hus, mem_erase.mpr ⟨hut, mem_univ u⟩⟩
  exact (right_ne_zero_of_mul hne) (prod_eq_zero hmem (by simp [exclusion, hu]))

/-- Uniform cap for a bin with sufficiently small reciprocal sum. -/
theorem extra_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) (t : T) :
    extra r z t ≤ 8*x / Fintype.card T := by
  by_cases h : extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨s, hst, _, huniq⟩ := extra_support h
  have hcard : (2 : ℝ) ≤ Fintype.card T := by exact_mod_cast hm
  have hpos : 0 < (Fintype.card T : ℝ) - 1 := by linarith
  have hpos' : 0 < (Fintype.card T : ℝ) := by linarith
  unfold extra extraMark
  rw [sum_eq_single_of_mem s (mem_erase.mpr ⟨hst, mem_univ _⟩)]
  · have he := exclusion_prod_le hp hsum z ((univ.erase t).erase s)
    have hprod := prod_nonneg (s := (univ.erase t).erase s) (fun j _ => exclusion_nonneg (hp j) z)
    refine le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul ((mark_le _ _).trans (hr s)) he hprod (by positivity))
      (inv_nonneg.mpr hpos.le)) ?_
    field_simp
    nlinarith
  intro u hu hus
  have hd : ¬ r u ∣ z := fun hd => hus (huniq u (mem_erase.mp hu).1 hd)
  simp [mark, hd]

/-- The bin average of the two-mark product has at most two nonzero terms. -/
theorem binWeight_le_of_cap {x R : ℝ}
    (hx : 0 ≤ x) (hR : 0 ≤ R) (hp : ∀ t, (r t).Prime)
    (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hcap : ∀ t z, extra r z t ≤ R) (z : ℕ) :
    binWeight r z ≤ (Fintype.card T : ℝ)⁻¹ * (2 * (2*x*R)) := by
  unfold binWeight
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  by_cases h : ∑ t, mark (r t) z * extra r z t = 0
  · rw [h]
    positivity
  obtain ⟨t, _, ht⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨s, hst, _, huniq⟩ := extra_support (right_ne_zero_of_mul ht)
  have hle (u : T) : mark (r u) z * extra r z u ≤ 2*x*R :=
    mul_le_mul ((mark_le _ _).trans (hr u)) (hcap u z) (extra_nonneg hp z u) (by positivity)
  rw [← sum_subset (subset_univ ({s,t} : Finset T)) ?_, sum_pair hst, two_mul]
  · exact add_le_add (hle s) (hle t)
  intro u _ hu
  have hd : ¬ r u ∣ z := by
    intro hd
    have hut : u ≠ t := fun he => hu (by simp [he])
    exact hu (by simp [huniq u hut hd])
  simp [mark, hd]

theorem binWeight_le {x : ℝ} (hx : 0 ≤ x) (hm : 2 ≤ Fintype.card T)
    (hp : ∀ t, (r t).Prime) (hr : ∀ t, (r t : ℝ) ≤ 2*x)
    (hsum : ∑ t, (r t : ℝ)⁻¹ ≤ 1/2) (z : ℕ) :
    binWeight r z ≤ (8*x / Fintype.card T)^2 := by
  refine le_trans (binWeight_le_of_cap hx (by positivity) hp hr
    (fun t y => extra_le hx hm hp hr hsum y t) z) ?_
  rw [div_eq_mul_inv]
  nlinarith [sq_nonneg (x * (Fintype.card T : ℝ)⁻¹)]

end Chowla.Entropy
