module

public import Chowla.Entropy.Dictionary
public import Chowla.Law.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted label tables for the ordinary cutoff law

The finite conditional entropy argument only needs the masses of the
joint public and private labels. The target can be any bounded observation.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable (u : Cut) (k : ℕ)

section Moments

variable {W Y : Obs}

/-- The mean of a bounded observation with a nonnegative weight. -/
def wmean (W Y : Obs) : ℝ := I u k (fun X n => W X n * Y X n) / I u k W

theorem wmean_mul (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hY : Bdd Y) :
    I u k W * wmean u k W Y = I u k (fun X n => W X n * Y X n) := by
  by_cases h : I u k W = 0
  · rw [h, zero_mul]
    obtain ⟨C, hC⟩ := hY
    have hle := (abs_I_le u k (hW.mul (show Bdd Y from ⟨C,hC⟩))).trans
      (I_mono u k (hW.mul (show Bdd Y from ⟨C,hC⟩)).abs (hW.mul (bdd_const C))
        (fun X n => by
          rw [abs_mul, abs_of_nonneg (hW₀ X n)]
          exact mul_le_mul_of_nonneg_left (hC X n) (hW₀ X n)))
    rw [I_mul_const u k hW, h, zero_mul] at hle
    exact (abs_nonpos_iff.mp hle).symm
  · exact mul_div_cancel₀ _ h

theorem weighted_shift_sq (hW : Bdd W) (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k (fun X n => W X n * (Y X n)^2) -
        I u k (fun X n => W X n * Y X n) * (2*a) + I u k W * a^2 := by
  have h₁ := hW.mul hY.sq
  have h₂ := (hW.mul hY).mul (bdd_const (2*a))
  have h₃ := hW.mul (bdd_const (a^2))
  rw [← I_mul_const u k (hW.mul hY), ← I_mul_const u k hW,
    ← I_sub u k h₁ h₂, ← I_add u k (h₁.sub h₂) h₃]
  exact I_congr u k fun _ _ _ _ => by ring

theorem weighted_shift_mean (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (a : ℝ) :
    I u k (fun X n => W X n * (Y X n - a)^2) =
      I u k W * (wmean u k W Y - a)^2 +
        I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  rw [weighted_shift_sq u k hW hY, weighted_shift_sq u k hW hY,
    ← wmean_mul u k hW hW₀ hY]
  ring

variable {K : Type*} [DecidableEq K]

/-- A bounded weight restricted to one joint label. -/
def onLabel (W : Obs) (s : ℕ → ℕ → K) (j : K) : Obs :=
  fun X n => if s X n = j then W X n else 0

theorem bdd_onLabel (hW : Bdd W) (s : ℕ → ℕ → K) (j : K) : Bdd (onLabel W s j) := by
  obtain ⟨C, hC⟩ := hW
  refine ⟨C, fun X n => ?_⟩
  unfold onLabel
  split
  · exact hC X n
  · simpa using (abs_nonneg (W X n)).trans (hC X n)

theorem onLabel_nonneg (hW₀ : ∀ X n, 0 ≤ W X n) (s : ℕ → ℕ → K) (j : K) (X n : ℕ) :
    0 ≤ onLabel W s j X n := by
  unfold onLabel
  split
  · exact hW₀ X n
  · exact le_rfl

theorem I_lookup [Fintype K] (hW : Bdd W) (s : ℕ → ℕ → K) (f : K → Obs)
    (hf : ∀ j, Bdd (f j)) :
    I u k (fun X n => W X n * f (s X n) X n) =
      ∑ j, I u k (fun X n => onLabel W s j X n * f j X n) := by
  rw [← I_sum u k univ (fun j X n => onLabel W s j X n * f j X n)
    (fun j _ => (bdd_onLabel hW s j).mul (hf j))]
  refine I_congr u k fun X n _ _ => ?_
  simp [onLabel, ite_mul]

end Moments

section Labels

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]

/-- Joint masses in the ordinary cutoff law. -/
def labelMass (W : Obs) (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : ℝ :=
  I u k (onLabel W s (b,i))

/-- The target mean within each joint label. -/
def targetMean (W : Obs) (s : ℕ → ℕ → B × Ω) (Y : V → Obs) (b : B) (v : V) (i : Ω) : ℝ :=
  wmean u k (onLabel W s (b,i)) (Y v)

/-- The part of the error common to all readings determined by the two labels. -/
def residualRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs) : ℝ :=
  ∑ b, ∑ v, ∑ i, rowMass (w b v) *
    I u k (fun X n => onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2)

/-- Integrated squared error across all rows. -/
def risk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (a : B → V → D → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v, ∑ d,
    w (s X n).1 v d * (Y v X n - a (s X n).1 v d (s X n).2)^2)

/-- Integrated squared error of the decoder. -/
def singleRisk (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (Y : V → Obs)
    (z : B → V → Ω → ℝ) : ℝ :=
  I u k (fun X n => W X n * ∑ v,
    rowMass (w (s X n).1 v) * (Y v X n - z (s X n).1 v (s X n).2)^2)

variable {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

omit [Fintype B] [Fintype Ω] in
theorem labelMass_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (b : B) (i : Ω) : 0 ≤ labelMass u k W s b i :=
  I_nonneg u k (bdd_onLabel hW s (b,i)) (onLabel_nonneg hW₀ s (b,i))

theorem residualRisk_nonneg (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hw : ∀ b v d, 0 ≤ w b v d)
    (hY : ∀ v, Bdd (Y v)) : 0 ≤ residualRisk u k W s w Y :=
  sum_nonneg fun b _ => sum_nonneg fun v _ => sum_nonneg fun i _ =>
    mul_nonneg (rowMass_nonneg (hw b v))
      (I_nonneg u k ((bdd_onLabel hW s (b,i)).mul
        ((hY v).sub (bdd_const (targetMean u k W s Y b v i))).sq)
        (fun X n => mul_nonneg (onLabel_nonneg hW₀ s (b,i) X n) (sq_nonneg _)))

private theorem at_label {Y : Obs} (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hY : Bdd Y) (w a : D → ℝ) :
    I u k (fun X n => W X n * ∑ d, w d * (Y X n - a d)^2) =
        I u k W * (∑ d, w d * (wmean u k W Y - a d)^2) +
        rowMass w * I u k (fun X n => W X n * (Y X n - wmean u k W Y)^2) := by
  let f (d : D) (X n : ℕ) := W X n * (Y X n - a d)^2
  have hf (d : D) : Bdd (f d) := hW.mul (hY.sub (bdd_const _)).sq
  calc
    _ = I u k (fun X n => ∑ d, w d * f d X n) := by
      refine I_congr u k fun X n _ _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun d _ => mul_left_comm _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun d X n => w d * f d X n) (fun d _ => (bdd_const _).mul (hf d)),
        mul_sum, rowMass, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun d _ => ?_
      rw [I_const_mul u k (w d) (hf d)]
      unfold f
      rw [weighted_shift_mean u k hW hW₀ hY]
      ring

theorem risk_eq_rowMse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (w : B → V → D → ℝ) (a : B → V → D → Ω → ℝ) :
    risk u k W s w Y a =
      rowMse (labelMass u k W s) w (targetMean u k W s Y) a + residualRisk u k W s w Y := by
  let f (j : B × Ω) (v : V) (X n : ℕ) :=
    ∑ d, w j.1 v d * (Y v X n - a j.1 v d j.2)^2
  have hf (j : B × Ω) (v : V) : Bdd (f j v) :=
    bdd_sum univ (fun d X n => w j.1 v d * (Y v X n - a j.1 v d j.2)^2)
      fun d _ => (bdd_const _).mul ((hY v).sub (bdd_const _)).sq
  have hf' (j : B × Ω) : Bdd (fun X n => ∑ v, f j v X n) :=
    bdd_sum univ (f j) fun v _ => hf j v
  unfold risk
  rw [I_lookup u k hW s (fun j X n => ∑ v, f j v X n) hf', Fintype.sum_prod_type]
  unfold rowMse residualRisk
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  simp only [← sum_add_distrib]
  rw [sum_comm (f := fun v i =>
    labelMass u k W s b i * (∑ d, w b v d * (targetMean u k W s Y b v i - a b v d i)^2) +
      rowMass (w b v) * I u k (fun X n =>
        onLabel W s (b,i) X n * (Y v X n - targetMean u k W s Y b v i)^2))]
  refine sum_congr rfl fun i _ => ?_
  have hWi := bdd_onLabel hW s (b,i)
  calc
    _ = I u k (fun X n => ∑ v, onLabel W s (b,i) X n * f (b,i) v X n) :=
      I_congr u k fun _ _ _ _ => mul_sum _ _ _
    _ = _ := by
      rw [I_sum u k univ (fun v X n => onLabel W s (b,i) X n * f (b,i) v X n)
        (fun v _ => hWi.mul (hf (b,i) v))]
      exact sum_congr rfl fun v _ => at_label u k hWi (onLabel_nonneg hW₀ s (b,i))
        (hY v) (w b v) (fun d => a b v d i)

end Labels
end Chowla.Entropy.Ordinary
