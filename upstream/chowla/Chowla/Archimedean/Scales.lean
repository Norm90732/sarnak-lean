module

public import Chowla.Archimedean.Margins
public import Chowla.Archimedean.Estimate
public import Chowla.Mellin.Target

/-! # The input ranges after moving to the integer center -/

@[expose] public section
noncomputable section
open Real

namespace Chowla.Terminal.ArchSpace
open Scene Ladder

variable {D : Scene} {a b B C : ℝ} {k : ℕ}
  (h : ArchSpace D.x D.j k a B C)
include h

theorem positive : 1 < (D.X:ℝ) :=
  lt_of_lt_of_le (by linarith [h.start] : 1 < D.x) (Nat.le_ceil _)

theorem log_lower : log D.x ≤ log (D.X:ℝ) :=
  log_le_log (by linarith [h.start]) (Nat.le_ceil _)

theorem r_lower : R D.x ≤ R D.X :=
  log_le_log (log_pos (by linarith [h.start])) h.log_lower

theorem r_upper : R D.X ≤ 2*R D.x := by
  have hx : 1 < D.x := by linarith [h.start]
  have h₁ : (D.X:ℝ) ≤ 2*D.x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ D.x)]
  have h₂ := log_le_log (zero_lt_one.trans h.positive) h₁
  rw [log_mul (by norm_num) (by linarith)] at h₂
  have h₃ : log (D.X:ℝ) ≤ 2*log D.x := by
    linarith [log_le_log (by norm_num) h.start]
  have h₄ := log_le_log (log_pos h.positive) h₃
  rw [log_mul (by norm_num) (log_pos hx).ne'] at h₄
  change R D.X ≤ log 2 + R D.x at h₄
  linarith [h.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

theorem save :
    exp ((1/400)*R D.x) ≤ Mellin.saving D.X := by
  unfold Mellin.saving
  rw [Real.rpow_def_of_pos (log_pos h.positive)]
  exact exp_le_exp.mpr (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h.r_lower (by norm_num))

theorem period_le : rate D.x k ≤ Mellin.saving D.X := by
  have he := rate_ge_one h.scale k
  exact (le_self_pow₀ he (by decide : 3 ≠ 0)).trans
    ((le_mul_of_one_le_left (pow_nonneg (rate_pos _ _).le _) (by norm_num)).trans
     (h.saving.trans h.save))

theorem budget :
    (D.X:ℝ)*(10^20 / Mellin.saving D.X)*rate D.x k ^ 2 ≤ D.X / rate D.x k := by
  have he : 0 < Mellin.saving D.X := (exp_pos _).trans_le h.save
  have ht := rate_pos D.x k
  field_simp
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.saving.trans h.save) (Nat.cast_nonneg _)

variable (hw : D.Window a b B C)
include hw

omit h in
theorem posP : 0 < (D.P:ℝ) := by exact_mod_cast (show 0 < D.P by have := hw.posP; omega)
omit h in
theorem posQ : 0 < (D.Q:ℝ) := by exact_mod_cast (show 0 < D.Q by have := hw.posQ; omega)

theorem small : D.h ≤ D.X := by
  have hh : 0 < D.h := lt_of_lt_of_le (by have : 0 < D.Q := Nat.cast_pos.mp (posQ hw); positivity) hw.length
  have ht : log (D.h:ℝ) ≤ log (D.X:ℝ) :=
    hw.upper.trans (h.length.trans h.log_lower)
  exact_mod_cast (log_le_log_iff (by positivity) (zero_lt_one.trans h.positive)).mp ht

theorem period_lt : rate D.x k < D.P :=
  h.period.trans_le ((exp_le_exp.mpr hw.lowerP).trans_eq (exp_log (posP hw)))

theorem q_upper : (D.Q:ℝ) ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  apply (log_le_log_iff (posQ hw) (by positivity)).mp
  rw [log_rpow hp]
  linarith [hw.upperQ,h.upper,h.log_lower]

theorem p_upper : (2*(⌈(D.P:ℝ)⌉₊:ℝ))^D.j ≤ (D.X:ℝ)^((1:ℝ)/10) := by
  have hp := zero_lt_one.trans h.positive
  have hp' := posP hw
  rw [Nat.ceil_natCast]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow hp,log_pow,log_mul (by positivity) hp'.ne']
  have hl : log 2 + log D.P ≤ 2*R D.x := by
    linarith [h.scale,hw.upperP,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg D.j),h.power,h.log_lower]

theorem q_lower (hb : 100 ≤ b) : (log (D.X:ℝ))^44 ≤ D.Q := by
  have hl := log_pos h.positive
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_pow]
  norm_num
  change 44*R D.X ≤ log D.Q
  linarith [h.r_upper,hw.lowerQ,mul_le_mul_of_nonneg_right hb
    (show 0 ≤ R D.x by linarith [h.scale]),h.scale]

theorem gap (hb : 100 ≤ b) : 2*(D.P:ℝ) ≤ D.Q := by
  have hp := posP hw
  apply (log_le_log_iff (by positivity) (posQ hw)).mp
  rw [log_mul (by norm_num) hp.ne']
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),h.scale,
    hw.upperP,hw.lowerQ,mul_le_mul_of_nonneg_right hb
      (show 0 ≤ R D.x by linarith [h.scale])]

end Chowla.Terminal.ArchSpace
