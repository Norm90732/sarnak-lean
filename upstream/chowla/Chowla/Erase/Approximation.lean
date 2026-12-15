module

public import Chowla.Erase.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximate dictionaries

The test need only lie within a specified sup norm distance of an entry.
Only the primes of the given band and the positions of the word are used.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace Chowla.Erase

variable {P : ℕ} {S : Finset ℕ}

/-- Worst-case deterministic bound for one array. -/
lemma norm_discrepancy_three (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : ℕ → ℕ → ℂ} (hA : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v‖ ≤ 1) (z : ℕ) :
    ‖discrepancy P S A z‖ ≤ 3 := by
  have hm : (0 : ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  rw [discrepancy, norm_div, Complex.norm_natCast, div_le_iff₀ hm]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun p hp => norm_row_le hP
    (hb p hp).1 (hb p hp).2 (hA p hp) z) ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]

lemma discrepancy_diff_div (A B : ℕ → ℕ → ℂ) (c : ℂ) (z : ℕ) :
    discrepancy P S (fun p v => (A p v - B p v) / c) z =
      (discrepancy P S A z - discrepancy P S B z) / c := by
  have hr (p : ℕ) :
      row P p (fun v => (A p v - B p v) / c) z = (row P p (A p) z - row P p (B p) z) / c := by
    simp only [row, ← mul_div_assoc, mul_sub, ← sum_div, sum_sub_distrib]
    rw [div_right_comm, sub_div]
  simp only [discrepancy, hr, ← sum_div, sum_sub_distrib]
  rw [div_right_comm, sub_div]

lemma norm_discrepancy_sub_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ p ∈ S, ∀ v ∈ range P, ‖A p v - B p v‖ ≤ δ) (z : ℕ) :
    ‖discrepancy P S A z - discrepancy P S B z‖ ≤ 3 * δ := by
  have h' : ∀ p ∈ S, ∀ v ∈ range P, ‖(A p v - B p v) / (δ : ℂ)‖ ≤ 1 := by
    intro p hp v hv
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ, div_le_iff₀ hδ, one_mul]
    exact h p hp v hv
  have hh := norm_discrepancy_three hP hs hb
    (A := fun p v => (A p v - B p v) / (δ : ℂ)) h' z
  rwa [discrepancy_diff_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hδ, div_le_iff₀ hδ] at hh

variable {D : Type*} [Fintype D] [Nonempty D]

/-- Supremum norm approximation on the relevant entries. -/
def Approximates (P : ℕ) (S : Finset ℕ) (A : D → ℕ → ℕ → ℂ)
    (B : ℕ → ℕ → ℂ) (δ : ℝ) : Prop :=
  ∃ d, ∀ p ∈ S, ∀ v ∈ range P, ‖B p v - A d p v‖ ≤ δ

/-- Pointwise estimate independent of how the test and its approximant were chosen. -/
theorem norm_le_worst_add (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : Approximates P S A B δ) (z : ℕ) :
    ‖discrepancy P S B z‖ ≤ worst P S A z + 3 * δ := by
  obtain ⟨d,hd⟩ := h
  have hh := norm_discrepancy_sub_le hP hs hb hδ (A := B) (B := A d) hd z
  have hw := norm_discrepancy_le (P := P) (S := S) A d z
  exact le_trans (norm_le_norm_sub_add _ (discrepancy P S (A d) z)) (by linarith only [hh,hw])

theorem approx_mean_le (hP : 0 < P) (hs : S.Nonempty)
    (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤ mean X (worst P S A) + 3 * δ := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  calc
    _ ≤ (∑ i ∈ range X, (worst P S A (i+1) + 3 * δ)) / (X : ℝ) :=
      div_le_div_of_nonneg_right
        (sum_le_sum fun i _ => norm_le_worst_add hP hs hb hδ (h (i+1)) (i+1)) hx.le
    _ = _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hx.ne']
      rfl

/-- Ordinary estimate with both the finite-cutoff and approximation costs. -/
theorem approx_ordinary_bound (hP : 0 < P) (hp : ∀ p ∈ S, Nat.Prime p)
    (hs : S.Nonempty) (hb : ∀ p ∈ S, P ≤ p ∧ p ≤ 2 * P)
    {A : D → ℕ → ℕ → ℂ} (hA : Bounded P S A)
    {B : ℕ → ℕ → ℕ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ n, Approximates P S A (B n) δ) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3)
    {X : ℕ} (hX : 0 < X) :
    mean X (fun n => ‖discrepancy P S (B n) n‖) ≤
      (1 + (modulus S : ℝ) / X) * price S.card (Fintype.card D) t + 3 * δ :=
  (approx_mean_le hP hs hb hδ h hX).trans
    (add_le_add_left (ordinary_bound hP hp hs hb hA ht ht' hX) _)

/-- This form allows the family of dictionaries to be chosen at the fixed
precision ε/6 before sending the band and cutoff parameters to infinity. -/
theorem approx_ordinary_small {ι : Type*} {l : Filter ι} {P : ι → ℕ} {S : ι → Finset ℕ}
    {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (nhds 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop, ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
      ∀ B : ℕ → ℕ → ℕ → ℂ, (∀ n, Approximates (P i) (S i) A (B n) (ε/6)) →
        mean X (fun n => ‖discrepancy (P i) (S i) (B n) n‖) < ε := by
  have he := ordinary_small hm hd hP hp hb (half_pos hε)
  filter_upwards [he, hP, hb, hm.eventually (eventually_gt_atTop 0)] with i hi hPi hbi hmi
  filter_upwards [hi, eventually_gt_atTop 0] with X hU hX
  intro A hA B hB
  have hh := approx_mean_le hPi (card_pos.mp hmi) hbi
    (show 0 < ε/6 by positivity) hB hX
  linarith only [hh,hU A hA]

end Chowla.Erase
