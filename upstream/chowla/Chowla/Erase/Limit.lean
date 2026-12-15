module

public import Chowla.Erase.Ordinary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Limits for prime deletion

The period estimate becomes small when the log of the number of arrays
is little-o of the number of primes. No growth assumption on the product
of the primes relative to the band index is needed in the iterated limit.
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Topology
namespace Chowla.Erase

variable {ι : Type*} {l : Filter ι}
variable {P : ι → ℕ} {S : ι → Finset ℕ}
variable {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]

/-- A fixed parameter can be used at every sufficiently late band. -/
lemma price_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/3 ∧
      ∀ᶠ i in l, price (S i).card (Fintype.card (D i)) t < ε := by
  have h4 := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)).comp hm
  have hR : Tendsto
      (fun i => Real.log (4 * Fintype.card (D i)) / (S i).card) l (𝓝 0) := by
    refine (show Tendsto (fun i => Real.log 4 / (S i).card +
      Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0) from
        by simpa using h4.add hd).congr' ?_
    filter_upwards with i
    have hD : 0 < (Fintype.card (D i) : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [Real.log_mul (by norm_num) hD.ne', add_div]
  let t := min (ε / 40) (1/3)
  have ht : 0 < t := lt_min (by positivity) (by norm_num)
  refine ⟨t, ht, min_le_right _ _, ?_⟩
  have hT : Tendsto (fun i => price (S i).card (Fintype.card (D i)) t) l
      (𝓝 (18 * t)) := by
    simpa only [price, mul_zero, zero_div, add_zero] using
      (tendsto_const_nhds (x := 18 * t)).add ((hR.const_mul 2).div_const t)
  exact hT.eventually (gt_mem_nhds (by linarith [show t ≤ ε/40 from min_le_left _ _]))

/-- Main complete-period limit for a growing dictionary, uniform in its entries. -/
theorem cost_tendsto (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {A : ∀ i, D i → ℕ → ℕ → ℂ} (hA : ∀ᶠ i in l, Bounded (P i) (S i) (A i)) :
    Tendsto (fun i => cost (P i) (S i) (A i)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd he
  filter_upwards [hP, hp, hb, hA, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hAi hui hmi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (cost_nonneg _)]
  exact (period_bound hPi hpi (card_pos.mp hmi) hbi hAi ht ht').trans_lt hui

/-- First let the ordinary cutoff tend to infinity, then let the band grow.
The dictionary itself can be chosen after both parameters have been fixed. -/
theorem ordinary_small (hm : Tendsto (fun i => (S i).card) l atTop)
    (hd : Tendsto (fun i => Real.log (Fintype.card (D i)) / (S i).card) l (𝓝 0))
    (hP : ∀ᶠ i in l, 0 < P i)
    (hp : ∀ᶠ i in l, ∀ p ∈ S i, Nat.Prime p)
    (hb : ∀ᶠ i in l, ∀ p ∈ S i, P i ≤ p ∧ p ≤ 2 * P i)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ᶠ X : ℕ in atTop,
      ∀ A : D i → ℕ → ℕ → ℂ, Bounded (P i) (S i) A →
        mean X (worst (P i) (S i) A) < ε := by
  obtain ⟨t,ht,ht',hu⟩ := price_small hm hd hε
  filter_upwards [hP, hp, hb, hu, hm.eventually (eventually_gt_atTop 0)]
    with i hPi hpi hbi hui hmi
  let c := price (S i).card (Fintype.card (D i)) t
  have hT : Tendsto (fun X : ℕ => (1 + (modulus (S i) : ℝ) / X) * c) atTop (𝓝 c) := by
    simpa only [add_zero, one_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_div_atTop_nhds_zero_nat (modulus (S i) : ℝ))).mul_const c
  filter_upwards [eventually_gt_atTop 0, hT.eventually (gt_mem_nhds hui)] with X hX hU
  exact fun _ hA => (ordinary_bound hPi hpi (card_pos.mp hmi) hbi hA ht ht' hX).trans_lt hU

end Chowla.Erase
