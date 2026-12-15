module

public import Chowla.Basic
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Algebra.BigOperators.Field

/-! # Dyadic averages for the local uniformity criterion -/

@[expose] public section
open Filter
open scoped Topology
namespace Chowla.Reverse

/-- Average over the integer starts X ≤ n < 2X. -/
noncomputable def dyadic (X : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico X (2 * X), f n) / X

private theorem card_interval (X : ℕ) : (Finset.Ico X (2 * X)).card = X := by
  rw [Nat.card_Ico]
  omega

theorem dyadic_le_one {X : ℕ} (hX : 0 < X) {f : ℕ → ℝ}
    (hf : ∀ n ∈ Finset.Ico X (2 * X), f n ≤ 1) : dyadic X f ≤ 1 := by
  rw [dyadic, div_le_iff₀ (by positivity : (0 : ℝ) < X)]
  simpa only [Finset.sum_const, card_interval, nsmul_eq_mul, mul_one, one_mul] using Finset.sum_le_sum hf

theorem dyadic_pow_le {X : ℕ} (hX : 0 < X) {f : ℕ → ℝ}
    (hf : ∀ n, 0 ≤ f n) (k : ℕ) :
    dyadic X f ^ k ≤ dyadic X (fun n => f n ^ k) := by
  have hw : ∑ _n ∈ Finset.Ico X (2 * X), (X : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, card_interval, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]
  have h := Real.pow_arith_mean_le_arith_mean_pow (Finset.Ico X (2 * X))
    (fun _ => (X : ℝ)⁻¹) f (fun _ _ => by positivity) hw (fun n _ => hf n) k
  simpa only [dyadic, ← Finset.mul_sum, div_eq_inv_mul] using h

theorem dyadic_sum {ι : Type} [Fintype ι] (X : ℕ) (f : ι → ℕ → ℝ) :
    dyadic X (fun n => ∑ p, f p n) = ∑ p, dyadic X (f p) := by
  unfold dyadic
  rw [Finset.sum_comm, Finset.sum_div]

theorem dyadic_div (X : ℕ) (a : ℝ) (f : ℕ → ℝ) :
    dyadic X (fun n => f n / a) = dyadic X f / a := by
  unfold dyadic
  rw [← Finset.sum_div, div_right_comm]

private theorem sum_range_eq_mean (f : ℕ → ℝ) {k : ℕ} (hk : 0 < k) :
    ∑ n ∈ Finset.range k, f n = f 0 + ((k - 1 : ℕ) : ℝ) * mean (k - 1) f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Finset.sum_range_succ', Nat.succ_sub_one, add_comm]
  rcases Nat.eq_zero_or_pos k with rfl | hk'
  · simp
  · rw [mean, mul_div_cancel₀ _ (by positivity)]

/-- The endpoint at X is included and the endpoint at 2X is excluded. -/
theorem eventually_dyadic_le {f : ℕ → ℝ}
    (hf : Tendsto (fun N => mean N f) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, dyadic X f ≤ δ := by
  obtain ⟨K, hK⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hf (δ / 4) (by positivity))
  simp only [Real.dist_eq, sub_zero, abs_lt] at hK
  refine eventually_atTop.2 ⟨K + 2, fun X hX => ?_⟩
  have hpos : 0 < X := by omega
  rw [dyadic, div_le_iff₀ (by positivity : (0 : ℝ) < X), Finset.sum_Ico_eq_sub _ (by omega),
    sum_range_eq_mean f (by omega : 0 < 2 * X), sum_range_eq_mean f hpos]
  have h₂ : (((2 * X - 1 : ℕ) : ℝ) * mean (2 * X - 1) f) ≤ (2 * X : ℝ) * (δ / 4) :=
    (mul_le_mul_of_nonneg_left (hK (2 * X - 1) (by omega)).2.le
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le (2 * X) 1)) (by positivity))
  have h₁ : ((X - 1 : ℕ) : ℝ) * (-mean (X - 1) f) ≤ (X : ℝ) * (δ / 4) :=
    (mul_le_mul_of_nonneg_left (neg_le.mp (hK (X - 1) (by omega)).1.le)
      (Nat.cast_nonneg _)).trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast (Nat.sub_le X 1)) (by positivity))
  nlinarith [show (0 : ℝ) < X by positivity]

end Chowla.Reverse
