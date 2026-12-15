module

public import Chowla.Gram.Density
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # A finite logarithmic supply of disjoint dyadic slots

Begin at an exponent close to (log log H)². For any fixed number of
doublings the last slot remains below H to any fixed positive power.
The first slot exceeds every fixed power of log H.
-/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Gram

/-- Lower weight common to the two matched families. -/
def slotWeight (ξ : ℝ) (k : ℕ) : ℝ := ξ / (256*k)

lemma slot_block {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ξ/512 ≤ ∑ k ∈ Ico m (2*m), slotWeight ξ k := by
  calc
    _ = ∑ _k ∈ Ico m (2*m), ξ / (256*(↑(2*m):ℝ)) := by
      rw [sum_const, Nat.card_Ico,show 2*m-m = m by omega,nsmul_eq_mul]
      push_cast
      field_simp; ring
    _ ≤ _ := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
      have hh := hm.trans_le h₁
      exact div_le_div_of_nonneg_left hξ (by positivity)
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂.le) (by norm_num))

lemma slot_sum {m : ℕ} (hm : 0 < m) {ξ : ℝ} (hξ : 0 ≤ ξ) (J : ℕ) :
    (J:ℝ)*(ξ/512) ≤ ∑ k ∈ Ico m (2^J*m), slotWeight ξ k := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hh : 0 < 2^J*m := by positivity
    have hlo : m ≤ 2^J*m := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ',mul_assoc,← sum_Ico_consecutive _ hlo (by omega : 2^J*m ≤ 2*(2^J*m)),
      Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (slot_block hh hξ)

def firstSlot (H : ℕ) : ℕ := ⌈log (log H)^2⌉₊

def slots (H J : ℕ) := Ico (firstSlot H) (2^J * firstSlot H)

lemma log_atTop : Tendsto (fun H : ℕ => log H) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma loglog_atTop : Tendsto (fun H : ℕ => log (log H)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_atTop

lemma firstSlot_atTop : Tendsto firstSlot atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [loglog_atTop.eventually_ge_atTop m, loglog_atTop.eventually_ge_atTop 1]
    with H h h'
  exact_mod_cast h.trans ((le_self_pow₀ h' (by decide : 2 ≠ 0)).trans
    (Nat.le_ceil (log (log (H:ℝ))^2)))

lemma eventually_slot_sum {ξ ε : ℝ} (hξ : 0 < ξ) (he : 0 < ε) :
    ∃ J : ℕ, ∀ᶠ H : ℕ in atTop, 10^6 < (∑ k ∈ slots H J, slotWeight ξ k)*ε^2 := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (10^6 / (ξ/512 * ε^2))
  have h := (div_lt_iff₀ (by positivity : 0 < ξ/512*ε^2)).mp hJ
  rw [← mul_assoc] at h
  refine ⟨J,?_⟩
  filter_upwards [firstSlot_atTop.eventually_gt_atTop 0] with H hH
  exact h.trans_le (mul_le_mul_of_nonneg_right (slot_sum hH hξ.le J) (sq_nonneg _))

lemma slot_power_lower (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k : ℕ, firstSlot H ≤ k → log H ^ A ≤ (↑(2^k:ℕ):ℝ) := by
  filter_upwards [log_atTop.eventually_gt_atTop 0,
    loglog_atTop.eventually_ge_atTop (2*A)] with H hH hl
  intro k hk
  have h : log (log (H:ℝ))^2 ≤ k :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hl' : 0 ≤ log (log (H:ℝ)) := le_trans (by positivity) hl
  have hlog : 1/2 ≤ log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)]
  rw [← Real.log_le_log_iff (pow_pos hH A) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow,Real.log_pow]
  linarith only [h,mul_le_mul_of_nonneg_right hl hl',
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k)]

lemma slot_power_upper {B : ℕ} (hb : 0 < B) (J : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ k ∈ slots H J, (↑(2*(2^k*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ) := by
  let K : ℝ := 2^J
  have hK : 0 < K := by unfold K; positivity
  have hh := (Real.isLittleO_pow_log_id_atTop (n := 2)).def (show 0 < 1/(200*K) by positivity)
  filter_upwards [eventually_gt_atTop 0, log_atTop.eventually hh,
    log_atTop.eventually_ge_atTop (200 * (log 2 + log B + K)),
    log_atTop.eventually_ge_atTop 0] with H hH hlog hlarge hpos
  intro k hmem
  change ‖log (log (H:ℝ))^2‖ ≤ 1/(200*K)*‖log (H:ℝ)‖ at hlog
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hpos] at hlog
  have hk : (k:ℝ) ≤ K * (firstSlot H:ℝ) := by
    unfold K
    exact_mod_cast (mem_Ico.mp hmem).2.le
  have he : (firstSlot H:ℝ) ≤ log (log H)^2 + 1 :=
    (Nat.ceil_lt_add_one (sq_nonneg _)).le
  have h₁ := hk.trans (mul_le_mul_of_nonneg_left he hK.le)
  have h₂ : K * log (log H)^2 ≤ log H / 200 := by
    apply (mul_le_mul_of_nonneg_left hlog hK.le).trans
    exact le_of_eq (by field_simp)
  have h₃ : (k:ℝ) * log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  push_cast
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_rpow (by positivity)]
  linarith only [h₁,h₂,h₃,hlarge]

end Chowla.Gram
