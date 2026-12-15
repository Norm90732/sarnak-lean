module

public import Chowla.Lift.Expansion
public import Chowla.Lift.Scale
public import Chowla.Paths.Scale

/-! # Absorbing the two mixing errors with a uniform polynomial density loss -/

@[expose] public section

namespace Chowla.Lift

open Filter Chowla.PrimeTwist.Spectrum
noncomputable section

def maxDen (k : ℕ) (t : ℝ) := (2 * residueCost k / t)^2

def retained (k : ℕ) (t : ℝ) := t^2 / maxDen k t

def errorBound (k : ℕ) (t : ℝ) := errorCost k locationCost (retained k t)

variable {Y Q t : ℝ} {k N : ℕ}

theorem maxDen_pos (hk : 0 < k) (ht : 0 < t) : 0 < maxDen k t := by
  have := residueCost_pos hk
  unfold maxDen
  positivity

theorem retained_pos (hk : 0 < k) (ht : 0 < t) : 0 < retained k t :=
  div_pos (pow_pos ht _) (maxDen_pos hk ht)

theorem errorBound_pos (hk : 0 < k) (ht : 0 < t) : 0 < errorBound k t := by
  have := retained_pos hk ht
  have := locationCost_pos
  have := zero_lt_one.trans_le (cost_pos k)
  unfold errorBound errorCost gain
  positivity

theorem retained_eq (k : ℕ) (t : ℝ) :
    retained k t = t^4 / (2*residueCost k)^2 := by
  unfold retained maxDen
  rw [div_pow,div_div_eq_mul_div]
  ring

/-- Numerical conditions at the last height. No condition here depends on
the graph, frequency values, initial height, or prescribed density. -/
structure MixingSize (N : ℝ) (k : ℕ) : Prop where
  residue : 4 * (discrepancyConst * 2) * N^(-(2:ℝ)/3) ≤ N^(-(1:ℝ)/10)
  modulus : 4 * (2 * residueCost k)^2 * N^((1:ℝ)/5) ≤ N^((1:ℝ))
  location : (2 * (2 * residueCost k)^2 *
    (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost)) * N^(-(2:ℝ)/3) ≤
      N^(-(2:ℝ)/5)

theorem eventually_mixing_size (k : ℕ) : ∀ᶠ N : ℝ in atTop, MixingSize N k := by
  filter_upwards [Paths.absorb (by norm_num : -(2:ℝ)/3 < -1/10)
    (4 * (discrepancyConst * 2)),
    Paths.absorb (by norm_num : (1:ℝ)/5 < 1) (4 * (2 * residueCost k)^2),
    Paths.absorb (by norm_num : -(2:ℝ)/3 < -2/5)
      (2 * (2 * residueCost k)^2 *
        (2 * (discrepancyConst * (4*(2*width k+1)+1)) + locationCost))] with N h1 h2 h3
  exact ⟨h1,h2,h3⟩

theorem MixingSize.residue_le (h : MixingSize N k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : residueError N ≤ t/4 := by
  unfold residueError
  linarith only [h.residue,ht]

theorem MixingSize.den_lt (h : MixingSize N k) (hs : Scale Y Q N)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) : maxDen k t < Q := by
  have hn := hs.npos
  have ht0 := (Real.rpow_pos_of_pos hn _).trans_le ht
  have h1 : t⁻¹ ≤ (N:ℝ)^((1:ℝ)/10) := by
    rw [neg_div,Real.rpow_neg hn.le] at ht
    exact inv_le_of_inv_le₀ (by positivity) ht
  have h2 : (t⁻¹)^2 ≤ (N:ℝ)^((1:ℝ)/5) := by
    apply (pow_le_pow_left₀ (by positivity) h1 2).trans
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hm := h.modulus
  rw [Real.rpow_one] at hm
  unfold maxDen
  rw [div_eq_mul_inv,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg (2 * residueCost k)),
    hm,hs.count,hs.qpos]

theorem MixingSize.location_le (h : MixingSize N k) (hs : Scale Y Q N) (hk : 0 < k)
    (ht : (N:ℝ)^(-(1:ℝ)/10) ≤ t) :
    locationError (width k) N + locationCost / Y ≤ retained k t / 2 := by
  have hn := hs.npos
  have hY := hs.ypos
  have ha := residueCost_pos hk
  have hb := locationCost_pos
  have hu : Y⁻¹ ≤ (N:ℝ)^(-(2:ℝ)/3) := by
    have hdiv := one_div_le_one_div_of_le hn hs.size
    rw [one_div,one_div] at hdiv
    apply hdiv.trans
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hs.n16]) (by norm_num)
  have h4 : (N:ℝ)^(-(2:ℝ)/5) ≤ t^4 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) ht 4)
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num
  have hε := h.location.trans h4
  have hcost := mul_le_mul_of_nonneg_left hu hb.le
  rw [retained_eq, le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
  unfold locationError
  rw [div_eq_mul_inv locationCost Y]
  linarith only [hε,mul_le_mul_of_nonneg_right hcost (sq_nonneg (2*residueCost k))]

end
end Chowla.Lift
