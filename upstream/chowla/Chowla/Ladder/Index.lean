module

public import Chowla.Ladder.Route
public import Chowla.Ladder.Step

/-! # The powers of two for a simultaneous pair of bands -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def Index (H k : ℕ) : Prop :=
  (H:ℝ)^(29/400:ℝ) ≤ k ∧ (k:ℝ) ≤ (H:ℝ)^(19/240:ℝ)

def fence (H : ℕ) : ℝ := (H:ℝ)^(19/240:ℝ)+1

/-- Prime bands with half-open endpoints. -/
structure Narrow (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop where
  prime : ∀ p ∈ P, Nat.Prime p
  nonempty : P.Nonempty
  range : ∀ p ∈ P, (2:ℝ)^k ≤ p ∧ (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ

variable {H k ℓ T : ℕ} {X Y ξ : ℝ} {P Q : Finset ℕ}

theorem Narrow.edge (hp : Narrow P k ξ) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P X ((2:ℝ)^k*X) H (2^k*H) ξ := by
  refine Edge.of_band (B := 2^k) hp.prime hp.nonempty hx hh (by positivity)
    (by push_cast; rfl) rfl hξ hξ' ?_
  intro p hm
  push_cast
  exact ⟨(hp.range p hm).1,(hp.range p hm).2.le⟩

theorem Narrow.shifted_edge (hp : Narrow P (k-ℓ) ξ) (hl : ℓ ≤ k) (hx : 0 < X) (hh : 0 < H)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1) :
    Edge P ((2:ℝ)^ℓ*X) ((2:ℝ)^k*X) (2^ℓ*H) (2^k*H) ξ := by
  have h := hp.edge (X := (2:ℝ)^ℓ*X) (H := 2^ℓ*H) (by positivity) (by positivity) hξ hξ'
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl,← mul_assoc,← pow_add,
    Nat.sub_add_cancel hl] at h
  exact h

theorem Narrow.upper (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    (p:ℝ) < 2^(k+1) := by
  rw [pow_succ]
  refine (hp.range _ hm).2.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hξ

theorem Narrow.disjoint (hp : Narrow P k ξ) (hq : Narrow Q (k-ℓ) ξ)
    (hl : ℓ ≤ k) (hl' : 0 < ℓ) (hξ : ξ ≤ 1) : Disjoint P Q := by
  refine Finset.disjoint_left.mpr fun p h₁ h₂ => ?_
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : k-ℓ+1 ≤ k)
  exact (hq.upper hξ h₂).not_ge (hh.trans (hp.range p h₁).1)

theorem Narrow.log_lt (hp : Narrow P k ξ) (hξ : ξ ≤ 1) {p : ℕ} (hm : p ∈ P) :
    Real.log p < (k:ℝ)+1 := by
  have hp' := (hp.prime p hm).pos
  have h := Real.log_lt_log (by positivity) (hp.upper hξ hm)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at h
  exact h.trans_le (mul_le_of_le_one_right (by positivity)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]))

theorem Index.fence_bound (hi : Index H k) (ht : H ≤ T) :
    (k:ℝ)+1 ≤ fence T := by
  exact add_le_add_left (hi.2.trans (Real.rpow_le_rpow (by positivity)
    (by exact_mod_cast ht : (H:ℝ) ≤ T) (by norm_num))) 1

theorem Index.log_upper (hi : Index H k) (hh : 0 < H) :
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) := by
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity)
    (show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans
    (hi.2.trans <| Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh) (by norm_num))

/-- Sufficiently large H separates the two bands and puts the first
dyadic endpoint in the interval of §A.5. -/
theorem index_eventually :
    ∀ᶠ H : ℕ in atTop, ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
      ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) := by
  have hs := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 29/400 - 1/15)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,hs.eventually_gt_atTop 3] with H hh h
  intro k ℓ hi g
  change 3 < (H:ℝ)^(29/400 - 1/15:ℝ) at h
  have hlarge : 3*(H:ℝ)^(1/15:ℝ) < (k:ℝ) := by
    apply lt_of_lt_of_le _ hi.1
    have hb := mul_lt_mul_of_pos_right h (by positivity : 0 < (H:ℝ)^(1/15:ℝ))
    rw [← Real.rpow_add (by positivity),sub_add_cancel] at hb
    exact hb
  constructor
  · exact_mod_cast (g.bounds.2.trans_lt hlarge)
  · have hlog : 1/2 ≤ Real.log 2 := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    have hb := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hh : (1:ℝ) ≤ H)
      (by norm_num : (1/20:ℝ) ≤ 1/15)
    rw [Real.log_pow]
    linarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

/-- The small dyadic bands lie below every fixed positive power of
log X when the target length is at most 2R^12, R = log log X. -/
theorem fence_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ R : ℝ in atTop, ∀ T : ℕ, (T:ℝ) ≤ 2*R^12 → fence T < a*R := by
  have ht := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/20)).eventually
    (gt_mem_nhds (by positivity : 0 < a/3))
  filter_upwards [ht,eventually_ge_atTop 1] with R hR hpos
  intro T hT
  have hp : 0 < R := by linarith
  have h₁ : (T:ℝ)^(19/240:ℝ) ≤ 2*R^(19/20:ℝ) := by
    refine le_trans (Real.rpow_le_rpow (by positivity) hT (by norm_num : (0:ℝ) ≤ 19/240)) ?_
    rw [Real.mul_rpow (by norm_num) (by positivity),← Real.rpow_natCast_mul hp.le]
    have he : ((12:ℕ):ℝ) * (19/240:ℝ) = 19/20 := by norm_num
    rw [he]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (by norm_num : (19/240:ℝ) ≤ 1)
  have h₂ : R^(19/20:ℝ) < a/3 * R := by
    have hb := mul_lt_mul_of_pos_right hR hp
    rw [← Real.rpow_add_one hp.ne',show -(1/20:ℝ)+1 = 19/20 by norm_num] at hb
    exact hb
  have h₃ := Real.one_le_rpow hpos (by norm_num : (0:ℝ) ≤ 19/20)
  unfold fence
  linarith

end Chowla.Ladder
