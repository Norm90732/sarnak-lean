module

public import Chowla.Swap.Deviation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive observations under prime swaps

Changing p to q sends the positive prefix of length bX to a subset
of the q-multiples in the prefix of length 2bX. Summing first and
then using the second coordinate deviation controls the total cost
without any independence assumption on the observation.
-/

@[expose] public section
noncomputable section
open Filter Finset Chowla.Law
namespace Chowla.Swap

variable (u : Cut) (b : ℕ) {f : Obs}

lemma bdd_guard_dvd (d : ℕ) (hf : Bdd f) :
    Bdd fun X n => if d ∣ n then f X n else 0 := by
  simpa only [ite_mul, one_mul, zero_mul] using (bdd_dvd d).mul hf

lemma bdd_swap (p q : ℕ) (hf : Bdd f) :
    Bdd fun X n => if p ∣ n then f X (q*(n/p)) else 0 :=
  bdd_guard_dvd p (hf.comp (fun n => q*(n/p)))

lemma sum_dvd_mul (N d : ℕ) (g : ℕ → ℝ) :
    (∑ i ∈ range N, if d ∣ i + 1 then g (i+1) else 0) =
      ∑ i ∈ range (N / d), g (d * (i + 1)) := by
  rw [← sum_dvd_div N d (fun n => g (d*n))]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : d ∣ i + 1
  · rw [ite_eq_left hi, ite_eq_left hi, Nat.mul_div_cancel' hi]
  · rw [ite_eq_right hi, ite_eq_right hi]

/-- Changing a divisor p into q at most twice as large, for a nonnegative
observation. This holds already on every finite grid. -/
theorem I_swap_le {p q : ℕ} (hf : Bdd f) (h0 : ∀ X n, 0 ≤ f X n)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ 2*p) :
    I u b (fun X n => if p ∣ n then f X (q*(n/p)) else 0) ≤
      I u (2*b) (fun X n => if q ∣ n then f X n else 0) := by
  apply le_of_tendsto_of_tendsto (tendsto_I u b (bdd_swap p q hf))
    (tendsto_I u (2*b) (bdd_guard_dvd q hf))
  refine Eventually.of_forall fun X => ?_
  have hlen : b * X / p ≤ 2 * b * X / q := by
    apply (Nat.le_div_iff_mul_le hq).mpr
    calc
      _ ≤ b * X / p * (2 * p) := Nat.mul_le_mul_left _ hqp
      _ = 2 * (b * X / p * p) := by ring
      _ ≤ 2 * (b * X) := Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le hp).mp le_rfl)
      _ = _ := by rw [Nat.mul_assoc]
  simp only [raw]
  rw [sum_dvd_div (b*X) p (fun n => f X (q*n)), sum_dvd_mul (2*b*X) q (f X)]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono hlen) (fun i _ _ => h0 X _)

/-- Aggregate transport bound with the reciprocal mass of the second
coordinates in the main term and that of the first in the error. -/
theorem I_swap_sum_le {B : ℕ} (s : Finset (ℕ × ℕ))
    (hs : ∀ a ∈ s, Nat.Prime a.1 ∧ Nat.Prime a.2 ∧ B < a.1 ∧ a.1 < a.2 ∧ a.2 ≤ 2 * a.1)
    (hd : ∀ a ∈ s, ∀ c ∈ s, a ≠ c → Disjoint ({a.1, a.2} : Finset ℕ) {c.1, c.2})
    {C : ℝ} (hf : ∀ X n, |f X n| ≤ C) (h0 : ∀ X n, 0 ≤ f X n) :
    I u b (fun X n => ∑ a ∈ s, if a.1 ∣ n then f X (a.2*(n/a.1)) else 0) ≤
      (∑ a ∈ s, (a.2 : ℝ)⁻¹) * I u (2*b) f +
      2 * (b : ℝ) * √(∑ a ∈ s, (a.1 : ℝ)⁻¹) * C := by
  let μ := ∑ a ∈ s, (a.2 : ℝ)⁻¹
  let w : Obs := fun _ n => ∑ a ∈ s, if a.2 ∣ n then (1 : ℝ) else 0
  have hw : Bdd w := bdd_sum s (fun a _ n => if a.2 ∣ n then (1 : ℝ) else 0)
    (fun a _ => bdd_dvd a.2)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hf 0 0)
  have hb : Bdd f := ⟨C, hf⟩
  have herr := (hw.sub (bdd_const μ)).abs
  calc
    _ ≤ I u (2*b) (fun X n => ∑ a ∈ s, if a.2 ∣ n then f X n else 0) := by
      rw [I_sum u b s (fun a X n => if a.1 ∣ n then f X (a.2*(n/a.1)) else 0)
            (fun a _ => bdd_swap _ _ hb),
          I_sum u (2*b) s (fun a X n => if a.2 ∣ n then f X n else 0)
            (fun a _ => bdd_guard_dvd _ hb)]
      refine sum_le_sum fun a ha => ?_
      obtain ⟨hp, hq, _, _, hqp⟩ := hs a ha
      exact I_swap_le u b hb h0 hp.pos hq.pos hqp
    _ = I u (2*b) (fun X n => w X n * f X n) := by
      simp only [w, sum_mul, ite_mul, one_mul, zero_mul]
    _ ≤ I u (2*b) (fun X n => μ * f X n + |w X n - μ| * C) := by
      apply I_mono u _ (hw.mul hb) (((bdd_const μ).mul hb).add (herr.mul (bdd_const C)))
      intro X n
      have hk := mul_le_mul (le_abs_self (w X n - μ)) ((le_abs_self _).trans (hf X n))
        (h0 X n) (abs_nonneg _)
      rw [sub_mul] at hk
      exact sub_le_iff_le_add'.mp hk
    _ ≤ _ := by
      rw [I_add u _ ((bdd_const μ).mul hb) (herr.mul (bdd_const C)),
        I_const_mul u _ _ hb, I_mul_const u _ herr]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (pair_deviation_le u b s hs hd).2 hC)

end Chowla.Swap
