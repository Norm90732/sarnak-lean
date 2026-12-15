module

public import Chowla.Raising.Rounding

/-! # Local block error estimates for rounding and approximation -/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Raise
open Entropy Entropy.Row

variable {N : ℕ} {K T δ E : ℝ} {a b c d z : Fin N → ℂ}

lemma pair_sub_right (a b c : Fin N → ℂ) : pair a (b-c) = pair a b - pair a c := by
  simp only [pair, Pi.sub_apply, map_sub, mul_sub, cav_sub]

lemma row_test_change {p : ℕ} {s : Fin p} (hN : 0 < N) (hp : p ≤ 2*N)
    (hδ : 0 ≤ δ) (hT : 0 ≤ T)
    (h : ∀ n, ‖a n - b n‖ ≤ spike s n * δ) (hz : ∀ n, ‖z n‖ ≤ T) :
    ‖pair (a-b) z‖ ≤ 3 * (δ * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw (Fin N)) (fun v => spike s v * (δ*T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun v => ?_
    rw [← mul_assoc]
    exact mul_le_mul (h v) (hz v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hp s) (mul_nonneg hδ hT)

lemma product_change (a b c d : ℂ) :
    ‖a * conj b - c * conj d‖ ≤ ‖a-c‖ * ‖b‖ + ‖c‖ * ‖b-d‖ := by
  rw [show a * conj b - c * conj d = (a-c) * conj b + c * conj (b-d) by
    rw [map_sub]; ring]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj])

lemma row_pair_change {p q : ℕ} {s : Fin p} {t : Fin q} (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (ha : ∀ n, ‖a n - c n‖ ≤ spike s n * δ) (hb : ∀ n, ‖b n - d n‖ ≤ spike t n * δ)
    (hc : ∀ n, ‖c n‖ ≤ spike s n * K) (hb' : ∀ n, ‖b n‖ ≤ spike t n * (2*K)) :
    ‖pair a b - pair c d‖ ≤ (3*K*δ) * overlap N s t := by
  rw [pair, pair, ← cav_sub, overlap, ← mul_avg]
  refine (norm_cav_le_avg uniformLaw_nonneg _).trans (avg_mono uniformLaw_nonneg fun v => ?_)
  refine (product_change ..).trans ?_
  have h₁ := mul_le_mul (ha v) (hb' v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hδ)
  have h₂ := mul_le_mul (hc v) (hb v) (norm_nonneg _) (mul_nonneg (spike_nonneg ..) hK)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma avg_distance (hN : 0 < N) (hE : 0 ≤ E) (he : energy (a-b) ≤ E^2) :
    avg (uniformLaw _) (fun v => ‖(a-b) v‖) ≤ E := by
  let : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
  have h := Real.le_sqrt_of_sq_le
    ((sq_mean_le_mean_sq uniformLaw_nonneg (sum_uniformLaw (Fin N))
      (fun v => ‖(a-b) v‖)).trans he)
  rwa [Real.sqrt_sq hE] at h

lemma pair_distance_left (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair a z - pair b z‖ ≤ E*K := by
  rw [← pair_sub]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  exact avg_mono uniformLaw_nonneg fun v => mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma pair_distance_right (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (hz : ∀ v, ‖z v‖ ≤ K) :
    ‖pair z a - pair z b‖ ≤ E*K := by
  rw [← pair_sub_right]
  refine (norm_pair_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (avg_distance hN hE he) hK)
  rw [← avg_mul]
  refine avg_mono uniformLaw_nonneg fun v => ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hz v) (norm_nonneg _)

lemma energy_distance (hN : 0 < N) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (he : energy (a-b) ≤ E^2) (ha : ∀ v, ‖a v‖ ≤ K) (hb : ∀ v, ‖b v‖ ≤ K) :
    ‖(energy a:ℂ) - (energy b:ℂ)‖ ≤ 2*(E*K) := by
  rw [← pair_self, ← pair_self, two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (pair b a) _).trans
    (add_le_add (pair_distance_left hN hE hK he ha) (pair_distance_right hN hE hK he hb))

end Chowla.Raise

