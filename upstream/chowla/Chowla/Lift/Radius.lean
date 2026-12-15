module

public import Chowla.Lift.Process

/-! # Uniformity of the cluster radii and their packing costs -/

@[expose] public section

namespace Chowla.Lift

open Filter Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

/-- Purely numerical radii. They depend only on the degree. -/
def enlarge (k : ℕ) (C : ℝ) := 6 * (2:ℝ)^k * C

def coverRadius (k : ℕ) (C : ℝ) := enlarge k (enlarge k C)

def geometricRadius (k : ℕ) : ℕ → ℝ
  | 0 => enlarge k (1/10)
  | i+1 => coverRadius k (coverRadius k (geometricRadius k i))

theorem geometricRadius_eq {α : Type*} (F : Frame α) (i : ℕ) :
    F.radii (baseRadius F) i = geometricRadius F.d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,ih]
    rfl

def coverCost (k : ℕ) :=
  let C := geometricRadius k 11
  let R := coverRadius k C
  4 * Clusters.width C * (Clusters.width (2*R))^2 * Clusters.width R

def moveCost (k : ℕ) := 2 * moveConst (coverRadius k (geometricRadius k 11))

def separationCost (k : ℕ) :=
  6 * ((2:ℝ)^k)^2 * enlarge k (coverRadius k (geometricRadius k 11))

/-- All three fixed constants are absorbed by a threshold independent of the
location set, the dyadic interval and the chosen frequencies. -/
theorem eventually_sized {k : ℕ} (hk : 0 < k) :
    ∀ᶠ L : ℝ in atTop, ∀ {α : Type*} (F : Frame α), F.d = k → L ≤ F.Q → L ≤ F.N →
      F.Q^(3*F.d) ≤ F.H → ∀ σ θ, F.weak ≤ σ → F.weak ≤ θ → θ ≤ 1 → Sized F σ θ := by
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop (separationCost k),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/10000)).eventually (eventually_ge_atTop 2),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (coverCost k : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 9/10)).eventually
      (eventually_ge_atTop (moveCost k : ℝ))] with L hl hq hbig hc hm
  intro α F hd hQ hN hH σ θ hσ hθ hu
  subst k
  have hL := zero_le_one.trans hl
  have hn := hl.trans hN
  have hr := Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 9/10)
  have h1 : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    exact hc.trans hr
  have h2 : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9:ℝ)/10) := by
    rw [geometricRadius_eq]
    have hm' : (moveCost F.d : ℝ) ≤ F.N^((9:ℝ)/10) := hm.trans hr
    unfold moveCost at hm'
    push_cast at hm'
    exact hm'
  refine ⟨F.ready_of_height (F.le_grow (by norm_num)) hn ?_ hH ?_
    (h1.trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))) hσ hθ hu,h1,h2⟩
  · exact hbig.trans (Real.rpow_le_rpow hL hN (by norm_num : (0:ℝ) ≤ 3/10000))
  rw [geometricRadius_eq]
  exact (hq.trans_le hQ).trans_le (by
    simpa only [pow_one] using pow_le_pow_right₀ F.hQ (show 1 ≤ F.d from hk))

end
end Chowla.Lift
