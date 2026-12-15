module

public import Chowla.Sieve
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Absorbing fixed powers of the prime majorization loss

The truncation parameter can be chosen before P, uniformly for all
larger scales, cyclic groups, and interval endpoints. -/

@[expose] public section
noncomputable section
open Filter OAI.Erdos3
open scoped Topology

namespace Chowla.Sieve

def lossConstant (s : ℕ) : ℝ :=
  2 * (52 * (2 : ℝ)^s + 1) * Real.exp 10

lemma lossConstant_pos (s : ℕ) : 0 < lossConstant s := by unfold lossConstant; positivity

lemma uniformityConstant_nonneg (s : ℕ) : 0 ≤ uniformityConstant s := by
  have := localConstant_nonneg (2^s)
  unfold uniformityConstant modelConstant
  positivity

lemma loss_le (s : ℕ) {R : ℕ} (hR : 0 < R) :
    loss s R ≤ lossConstant s * (R : ℝ)^9 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hl : (level s R : ℝ) ≤ (52 * (2 : ℝ)^s + 1) * R := by
    unfold level
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hR' (by positivity : 0 ≤ (2 : ℝ)^s)]
  unfold loss lossConstant
  calc
    _ ≤ 2 * ((52 * (2 : ℝ)^s + 1) * R) * (Real.exp 10 * (R : ℝ)^8) := by gcongr
    _ = _ := by ring

variable {s R P N : ℕ}

/-- An explicit estimate after multiplying by any prescribed power of the loss. -/
theorem power_uniformity [NeZero N] (hs : 0 < s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hN : P ≤ N) (a lo hi : ℕ) :
    (loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N))) ^ (2^s) ≤
      (lossConstant s ^ (a * 2^s) * uniformityConstant s) *
        ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R) := by
  rw [mul_pow, ← pow_mul]
  have hn : 0 ≤ gowersNorm s (fluctuation s R P lo hi (N := N)) := by
    cases s with
    | zero => omega
    | succ s => exact gowersNorm_nonneg _ _
  have hc := lossConstant_pos s
  refine (mul_le_mul (pow_le_pow_left₀ (loss_pos s hR).le (loss_le s hR) (a * 2^s))
    (uniformity hs hR hP hN lo hi) (pow_nonneg hn _) (by positivity)).trans ?_
  rw [mul_pow, ← pow_mul]
  exact le_of_eq (by ring)

/-- Fixed-order asymptotic form, with a uniform quantifier over all scales. -/
theorem eventually_power_uniformity (hs : 0 < s) (a : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R ^ a * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  let C := lossConstant s ^ (a * 2^s) * uniformityConstant s
  have hl : Tendsto (fun R : ℕ => C *
      ((R : ℝ) ^ (9 * (a * 2^s)) * (2⁻¹ : ℝ)^R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one (9 * (a * 2^s))
        (by positivity : 0 ≤ (2⁻¹ : ℝ)) (by norm_num)).const_mul C
  filter_upwards [eventually_gt_atTop 0, hl.eventually (gt_mem_nhds
    (pow_pos hε (2^s : ℕ)))] with R hR he
  intro P N _ hP hN lo hi
  exact le_of_pow_le_pow_left₀ (by positivity : (2:ℕ)^s ≠ 0) hε.le
    ((power_uniformity hs hR hP hN a lo hi).trans he.le)

theorem eventually_loss_uniformity (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℕ in atTop, ∀ {P N : ℕ} [NeZero N],
      threshold s R ≤ P → P ≤ N → ∀ lo hi,
      loss s R * gowersNorm s (fluctuation s R P lo hi (N := N)) ≤ ε := by
  simpa only [pow_one] using eventually_power_uniformity hs 1 hε

end Chowla.Sieve
