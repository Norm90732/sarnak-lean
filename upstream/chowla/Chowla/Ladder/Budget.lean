module

public import Chowla.Ladder.Scale
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # The common available reciprocal mass at two adjacent bands -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Ladder

def allowance (δ : ℝ) (k : ℕ) := width δ / (64*k)

variable {H : ℕ} {c : ℝ}

theorem allowance_nonneg (δ : ℝ) (k : ℕ) : 0 ≤ allowance δ k :=
  div_nonneg (width_nonneg _) (by positivity)

theorem index_sum (r : Room H) :
    Real.log H / 300 ≤ ∑ k ∈ indices H, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊left H⌋₊
  let B := ⌊right H⌋₊
  have h₀ := r.pos
  have h₁ : 1 ≤ left H := Real.one_le_rpow (by exact_mod_cast h₀) (by norm_num)
  have ha : 1 ≤ A := Nat.le_floor (by simpa using h₁)
  have hab : A ≤ B := Nat.floor_mono (widths h₀).1
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = indices H := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [mem_sdiff,mem_Ioc]
    omega
  have he : ∑ k ∈ indices H, 1 / (k:ℝ) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hl := harmonic_le_one_add_log A
  have hu := log_add_one_le_harmonic B
  have hla : Real.log A ≤ (29/400)*Real.log H := by
    have hlA : (A:ℝ) ≤ left H := Nat.floor_le (le_trans zero_le_one h₁)
    have hb := Real.log_le_log (by positivity : 0 < (A:ℝ)) hlA
    unfold left at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  have hub : (19/240)*Real.log H ≤ Real.log (↑(B+1):ℝ) := by
    have hle : right H ≤ (↑(B+1):ℝ) := by
      push_cast
      exact (Nat.lt_floor_add_one _).le
    have hb := Real.log_le_log (by unfold right; positivity : 0 < right H) hle
    unfold right at hb
    rw [Real.log_rpow (by positivity)] at hb
    exact hb
  linarith [r.log]

theorem allowance_sum (r : Room H) (hc : c ≤ 1) :
    1000000*(R H)^2 ≤ ∑ k ∈ indices H, allowance (threshold c H) k := by
  have hr : 0 < R H := by linarith [r.loglog]
  have hl : 0 < Real.log H := by linarith [r.log]
  have he : ∑ k ∈ indices H, allowance (threshold c H) k =
      width (threshold c H) / 64 * (∑ k ∈ indices H, 1 / (k:ℝ)) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold allowance
    ring
  rw [he]
  refine le_trans ?_ (mul_le_mul
    (div_le_div_of_nonneg_right (r.threshold_control hc).1 (by norm_num : (0:ℝ) ≤ 64))
    (index_sum r) (by positivity) (div_nonneg (width_nonneg _) (by norm_num)))
  field_simp
  linarith [r.budget,pow_pos hr 3]

theorem selection_price (r : Room H) (hc : c ≤ 1) :
    4 * (100 * (768 + 49152/scale H * ∑ i ∈ indices H, allowance (threshold c H) i)) <
      (∑ i ∈ indices H, allowance (threshold c H) i) * goal (threshold c H)^2 := by
  let S := ∑ i ∈ indices H, allowance (threshold c H) i
  have hr : 0 < R H := by linarith [r.loglog]
  have hs : 1000000*(R H)^2 ≤ S := allowance_sum r hc
  have hs' : 0 < S := lt_of_lt_of_le (by positivity) hs
  have hscale : 1000000000000*(R H)^2 ≤ scale H := by
    linarith [r.loglog_cube,r.budget,r.log_le]
  have hscale' : 0 < scale H := zero_lt_one.trans_le r.scale_one
  have h₁ : 4*(100*(49152 / scale H * S)) ≤ S/(2*R H^2) := by
    field_simp
    linarith [sq_nonneg (R H)]
  have h₂ : 4*(100*768) < S/(2*R H^2) := by
    field_simp
    linarith [pow_pos hr 2]
  have h₃ : S/(2*R H^2) + S/(2*R H^2) ≤ S * goal (threshold c H)^2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (r.threshold_control hc).2 2) hs'.le)
    exact le_of_eq (by field_simp; ring)
  change 4*(100*(768 + 49152/scale H * S)) < S * goal (threshold c H)^2
  linarith

end Chowla.Ladder
