module

public import Chowla.Sample.SeedScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Numerical schedule for the paired prime stages

Stage j starts at j = 0 and consumes the slots j k through (j+1) k − 1.
The upper envelopes for slot ranges are deterministic. They include the
constant in the elementary prime supply estimate.
-/

@[expose] public section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule

def u (Q : ℕ) : ℝ := log (log Q)
def m (Q : ℕ) : ℕ := ⌈100 * u Q⌉₊
def h (Q : ℕ) : ℕ := ⌈100 * log (u Q)⌉₊
def k (Q : ℕ) : ℕ := ⌈5 * log (u Q)⌉₊
def n (Q : ℕ) : ℕ := m Q * k Q

def v (Q i : ℕ) : ℝ :=
  if i < h Q * k Q then log (u Q)^10 else (n Q:ℝ)^6

def E (Q i : ℕ) : ℝ := u Q + 2 + ∑ t ∈ range i, 40 * v Q t

def X (Q i : ℕ) : ℝ := exp (exp (E Q i))

def cmp (Q j : ℕ) : ℝ :=
  if j < h Q then exp (5 * u Q) else exp (100 * (n Q:ℝ)^7)

def R (Q j : ℕ) : ℝ := (cmp Q j)^(k Q)

def B (Q : ℕ) (B₀ : ℝ) : ℕ → ℝ
  | 0 => B₀
  | j+1 => B Q B₀ j * (R Q j)^2

def g (Q j : ℕ) : ℝ := (u Q)^(19/10:ℝ) * (13/10:ℝ)^j
def rho (Q j : ℕ) : ℝ := exp (-(g Q j))
def theta (Q j : ℕ) : ℝ := exp (-(g Q j)/2)
def beta (Q : ℕ) : ℝ := ((2:ℝ)^(k Q))⁻¹
def L (Q : ℕ) : ℝ := (1 + 1/(n Q:ℝ)^2)^(k Q+1)

def early (Q : ℕ) : ℝ := 1 / (log (u Q))^2
def late (Q : ℕ) : ℝ := 1 / (u Q * log (u Q))
def slack (Q j : ℕ) : ℝ := if j < h Q then early Q else late Q

def e (Q : ℕ) (ε : ℝ) : ℕ → ℝ
  | 0 => √(ε/128)
  | j+1 => L Q * (e Q ε j + 2 * √(√(exp (8 * k Q / v Q (j * k Q)) - 1))) +
      2 * √(beta Q) + √(√(8 * (L Q * beta Q * rho Q j * R Q j / theta Q j)))


theorem rho_zero (Q : ℕ) : rho Q 0 = rho₀ Q := by simp [rho,g,u,rho₀]
theorem B_zero (Q : ℕ) (B₀ : ℝ) : B Q B₀ 0 = B₀ := rfl
theorem B_succ (Q : ℕ) (B₀ : ℝ) (j : ℕ) :
    B Q B₀ (j+1) = B Q B₀ j * (R Q j)^2 := rfl
theorem g_succ (Q j : ℕ) : g Q (j+1) = g Q j * (13/10) := by
  rw [g, g, pow_succ, mul_assoc]

theorem E_succ (Q i : ℕ) : E Q (i+1) = E Q i + 40 * v Q i := by
  simp only [E, sum_range_succ, add_assoc]

theorem X_pos (Q i : ℕ) : 0 < X Q i := exp_pos _
theorem X_gt_one (Q i : ℕ) : 1 < X Q i := one_lt_exp_iff.mpr (exp_pos _)
theorem log_X (Q i : ℕ) : log (X Q i) = exp (E Q i) := log_exp _
theorem v_nonneg (Q i : ℕ) : 0 ≤ v Q i := by unfold v; split <;> positivity
theorem E_mono (Q : ℕ) : Monotone (E Q) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [E_succ]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num) (v_nonneg ..))

theorem X_mono (Q : ℕ) : Monotone (X Q) := fun _ _ h =>
  exp_le_exp.mpr (exp_le_exp.mpr (E_mono Q h))

theorem cmp_pos (Q j : ℕ) : 0 < cmp Q j := by unfold cmp; split <;> exact exp_pos _
theorem R_pos (Q j : ℕ) : 0 < R Q j := pow_pos (cmp_pos ..) _
theorem B_pos (Q : ℕ) {B₀ : ℝ} (hb : 0 < B₀) (j : ℕ) : 0 < B Q B₀ j := by
  induction j with
  | zero => exact hb
  | succ j ih => exact mul_pos ih (pow_pos (R_pos ..) _)
theorem rho_pos (Q j : ℕ) : 0 < rho Q j := exp_pos _
theorem theta_pos (Q j : ℕ) : 0 < theta Q j := exp_pos _
theorem beta_pos (Q : ℕ) : 0 < beta Q := by unfold beta; positivity
theorem L_ge_one (Q : ℕ) : 1 ≤ L Q := one_le_pow₀ (le_add_of_nonneg_right (by positivity))

theorem u_atTop : Tendsto u atTop atTop := iterLog_atTop
theorem log_u_atTop : Tendsto (fun Q => log (u Q)) atTop atTop :=
  Real.tendsto_log_atTop.comp u_atTop

end Chowla.Sample.Schedule
