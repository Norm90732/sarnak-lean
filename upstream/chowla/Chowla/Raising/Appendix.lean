module

public import Chowla.Raising.Drift

/-! # Raising for the full range of levels in Appendix A.5

We use the one-hundredth power of the base length as a scale parameter.
The estimates are uniform for current lengths `H * B^j` as long as the
level and the logarithmic net constant are below this scale.
-/

@[expose] public section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic

def scale (H : ℕ) := (H:ℝ)^(1/100:ℝ)

/-- Common data for all levels above a base length `H`. The prime count
condition follows either from the upper weight cap and the dyadic count,
or from a direct lower bound in a narrow multiplicative interval. -/
structure Large (H B : ℕ) (P : Finset ℕ) (Z ξ z : ℝ) : Prop where
  pos : 0 < H
  base : 0 < B
  large : 100 ≤ scale H
  height : 100 ≤ z
  cost : exp z ≤ scale H
  lower : (H:ℝ)^(1/20:ℝ) ≤ log B
  upper : log B ≤ (H:ℝ)^(1/10:ℝ)
  width : exp (-z) ≤ ξ
  narrow : ξ ≤ 1
  center : 0 < Z
  fit : (B:ℝ) ≤ Real.sqrt (log Z)
  prime : ∀ p ∈ P, Nat.Prime p
  left : ∀ p ∈ P, B < p
  right : ∀ p ∈ P, (p:ℝ) ≤ B * (2:ℝ)^ξ
  count : (B:ℝ) ≤ 32 * exp z * log B * P.card

variable {H B j J : ℕ} {P : Finset ℕ} {Z ξ z δ C : ℝ} {W : Waves}

lemma scale_pow (H : ℕ) : scale H ^ 100 = H := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_fifth (H : ℕ) : scale H ^ 5 = (H:ℝ)^(1/20:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

lemma scale_tenth (H : ℕ) : scale H ^ 10 = (H:ℝ)^(1/10:ℝ) := by
  rw [scale, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

/-- The stage at level `j` in the walk. -/
def atLevel (H B : ℕ) (P : Finset ℕ) (Z ξ : ℝ) (j : ℕ) : Stage :=
  ⟨P, B, H * B^j, Z * (B:ℝ)^j, ξ⟩

namespace Large

variable (h : Large H B P Z ξ z)
include h

lemma nonempty : P.Nonempty := by
  by_contra hn
  have hb := h.count
  rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hb
  exact (Nat.cast_pos.mpr h.base : (0:ℝ) < B).not_ge hb

lemma scale_one : 1 ≤ scale H := by linarith [h.large]

lemma scale_lower : scale H ^ 5 ≤ log B := (scale_fifth H).trans_le h.lower

lemma log_one : 1 ≤ log B := (one_le_pow₀ h.scale_one).trans h.scale_lower

lemma base_large : H ≤ B := by
  have hu := zero_lt_one.trans_le h.scale_one
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hr : (H:ℝ) ≤ B := by
    rw [← scale_pow H]
    apply (Real.log_le_log_iff (pow_pos hu _) hB).mp
    rw [Real.log_pow, Nat.cast_ofNat]
    calc
      _ ≤ 100 * scale H := mul_le_mul_of_nonneg_left (Real.log_le_self hu.le) (by norm_num)
      _ ≤ scale H ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h.large hu.le
      _ ≤ scale H ^ 5 := pow_le_pow_right₀ h.scale_one (by decide : 2 ≤ 5)
      _ ≤ _ := h.scale_lower
  exact_mod_cast hr

lemma length_large (j : ℕ) : H ≤ H * B^j := Nat.le_mul_of_pos_right _ (pow_pos h.base _)

lemma log_length (hj : (j:ℝ)+4 ≤ scale H) :
    log (4 * ((H*B^j:ℕ):ℝ)) ≤ scale H ^ 11 := by
  have hH : (0:ℝ) < H := by exact_mod_cast h.pos
  have hB : (0:ℝ) < B := by exact_mod_cast h.base
  have hg := Real.log_le_log hH (show (H:ℝ) ≤ B by exact_mod_cast h.base_large)
  have h₁ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  have h₂ := h.upper.trans_eq (scale_tenth H).symm
  rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),
    Real.log_mul hH.ne' (by positivity), Real.log_pow]
  calc
    _ ≤ (j + 4 : ℝ) * log B := by linarith [h.log_one]
    _ ≤ scale H * scale H ^ 10 := mul_le_mul hj h₂ (zero_le_one.trans h.log_one)
      (zero_le_one.trans h.scale_one)
    _ = _ := by ring

lemma room (hj : (j:ℝ)+4 ≤ scale H) :
    (atLevel H B P Z ξ j).Room (scale H) z where
  large := h.large
  height := h.height
  cost := h.cost
  base := by rw [scale_pow]; exact_mod_cast h.base_large
  length := by rw [scale_pow]; exact_mod_cast h.length_large j
  logB := h.log_one
  logBase := h.upper.trans_eq (scale_tenth H).symm
  logLength := h.log_length hj
  count := h.count

lemma coprime (j : ℕ) (p : ℕ) (hp : p ∈ P) :
    Nat.Coprime p (B*(H*B^j)) := by
  have hn (m : ℕ) (hm : 0 < m) (hb : m ≤ B) : Nat.Coprime p m :=
    (h.prime _ hp).coprime_iff_not_dvd.mpr fun hd =>
      ((h.left p hp).not_ge ((Nat.le_of_dvd hm hd).trans hb))
  have hB := hn B h.base le_rfl
  exact hB.mul_right ((hn H h.pos h.base_large).mul_right (hB.pow_right j))

lemma center_fit (j : ℕ) : (B:ℝ)^2 ≤ log (Z * (B:ℝ)^j) := by
  have hb : (0:ℝ) < B := Nat.cast_pos.mpr h.base
  have hf := (Real.le_sqrt' hb).mp h.fit
  rw [Real.log_mul h.center.ne' (by positivity), Real.log_pow]
  exact le_add_of_le_of_nonneg hf (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans h.log_one))

/-- Uniform in the center, prime set, and current level. -/
lemma parameters (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H) :
    (atLevel H B P Z ξ j).Valid ∧
    (atLevel H B P Z ξ j).Budget z (samples (scale H)) (((H*B^j:ℕ):ℝ)⁻¹)
      (C * log (4 * ((H*B^j:ℕ):ℝ))) (exp (-z)) :=
  (h.room hj).valid_and_budget h.prime h.nonempty (fun _ hp => (h.left _ hp).le)
    h.right (h.coprime j) h.width h.narrow
    (mul_pos h.center (pow_pos (Nat.cast_pos.mpr h.base) _)) (h.center_fit j) hC hCu

/-- One level of the large-prime raising lemma. -/
theorem raised (hj : (j:ℝ)+4 ≤ scale H) (hC : 0 ≤ C) (hCu : C ≤ scale H)
    (hW : Relative W)
    (hnet : AtomNet W (H*B^j) (((H*B^j:ℕ):ℝ)⁻¹) (C * log (4 * ((H*B^j:ℕ):ℝ))))
    (happ : Approximation W P (H*B^(j+1)) (exp (-z))) :
    Ladder.Raised W P (Z * (B:ℝ)^j) (Z * (B:ℝ)^(j+1))
      (H*B^j) (H*B^(j+1)) ξ z := by
  obtain ⟨hv,hb⟩ := h.parameters hj hC hCu
  have hN : (atLevel H B P Z ξ j).N = H*B^(j+1) := by
    change B*(H*B^j) = _
    ring
  have hY : (atLevel H B P Z ξ j).Y = Z * (B:ℝ)^(j+1) := by
    change (B:ℝ)*(Z*(B:ℝ)^j) = _
    ring
  rw [← hN] at happ
  rw [← hY, ← hN]
  intros r k a hr hr₁ hk hk₁ ha hc
  exact hv.raised hW hb hnet happ hr hr₁ hk hk₁ ha hc

end Large

/-- Polynomials in the block length have logarithms linear in its log. -/
structure WaveNets (W : Waves) : Prop where
  relative : Relative W
  cover : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h : ℕ in Filter.atTop,
    AtomNet W h (h:ℝ)⁻¹ (C * log (4 * (h:ℝ)))

end Chowla.Raise

