module

public import Chowla.Entropy.CutMoments
public import Chowla.Entropy.Residual
import Mathlib.Tactic.Positivity

/-! # Row entropy contraction directly on an ordinary cutoff law -/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω]
  (u : Cut) (k : ℕ) {W : Obs} {Y : V → Obs} {w : B → V → D → ℝ}

theorem singleRisk_eq_mse_add (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v)) (w : B → V → D → ℝ)
    (z : B → V → Ω → ℝ) :
    singleRisk u k W s w Y z =
      mse (labelMass u k W s) w (targetMean u k W s Y) z + residualRisk u k W s w Y := by
  simpa only [singleRisk, risk, rowMse, mse, rowMass, ← sum_mul, mul_assoc] using
    (risk_eq_rowMse_add u k hW hW₀ s hY w (fun b v _ i => z b v i))

theorem sum_labelMass_mul (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (f : B → ℝ) :
    (∑ b, (∑ i, labelMass u k W s b i) * f b) =
      I u k (fun X n => W X n * f (s X n).1) := by
  rw [I_lookup u k hW s (fun j _ _ => f j.1) (fun _ => bdd_const _),
    Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => (I_mul_const u k (bdd_onLabel hW s (b,i)) (f b)).symm

theorem totalWeight_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) :
    totalWeight (labelMass u k W s) w =
      I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) := by
  rw [← sum_labelMass_mul u k hW s (fun b => ∑ v, rowMass (w b v))]
  unfold totalWeight
  exact sum_congr rfl fun b _ => by rw [← sum_mul, mul_comm]

theorem charge_eq_I (hW : Bdd W) (s : ℕ → ℕ → B × Ω) (μ : B → D → ℝ) (c : D → ℝ)
    (θ : ℝ) :
    charge (labelMass u k W s) μ c θ =
      I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ :=
  congrArg (· / θ) (sum_labelMass_mul u k hW s fun b => ∑ d, μ b d * c d)

theorem transfer_risk_bound (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (s : ℕ → ℕ → B × Ω) (hY : ∀ v, Bdd (Y v))
    (hw : ∀ b v d, 0 ≤ w b v d) {a : B → V → D → Ω → ℝ}
    {z : B → V → Ω → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ y, √(mse (labelMass u k W s) w y z) ≤ √(rowMse (labelMass u k W s) w y a) + δ) :
    √(singleRisk u k W s w Y z) ≤ √(risk u k W s w Y a) + δ := by
  rw [singleRisk_eq_mse_add u k hW hW₀ s hY, risk_eq_rowMse_add u k hW hW₀ s hY]
  exact transfer_residual_bound (labelMass_nonneg u k hW hW₀ s) hw
    (residualRisk_nonneg u k hW hW₀ s hw hY) hδ h _

variable [DecidableEq D] {M : B → D → Type*} [∀ b d, Fintype (M b d)]
  [∀ b d, DecidableEq (M b d)]

/-- Weighted Lemma 10 in the ordinary law. The sole sample data passed to
the decoder are the public label and one retained tuple. All dependence on
the cutoff and sample in the dictionary is through those finite data. -/
theorem cut_contraction_with_overlap_bound
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (μ : B → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (c : D → ℝ) (θ β : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hμ : ∀ b d, 0 ≤ μ b d)
    (hover : ∀ b d e, d ≠ e → (∑ v, w b v d * post (w b v) e) ≤ μ b d)
    (hc : ∀ d, 0 ≤ c d) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    ∃ S : Finset D, (∑ d ∈ S, c d) ≤ θ * ∑ d, c d ∧
      (∀ b r v, |decodeRows (labelMass u k W s) w A f S b r v| ≤ 1) ∧
      ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
        Fintype.card B * Real.exp (θ * ∑ d, c d) ∧
      ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
        √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
          √(risk u k W s w Y (readRows A f)) + 2*√β +
            √(√(8 * (I u k (fun X n => W X n * ∑ d, μ (s X n).1 d * c d) / θ))) := by
  have hm : totalWeight (labelMass u k W s) w ≤ 1 :=
    (totalWeight_eq_I u k hW s w).le.trans hmass
  have hc' (b : B) (d : D) : Real.log (Fintype.card (M b d)) ≤ c d := by
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card (M b d))).eq_or_lt with h | h
    · rw [← h, Real.log_zero]
      exact hc d
    · exact (Real.log_le_iff_le_exp h).mpr (hcard b d)
  obtain ⟨S, hs, hbound, hfin⟩ :=
    contraction_with_overlap_bound (labelMass u k W s) w μ A f c θ β
      (labelMass_nonneg u k hW hW₀ s) hw hm hb hβ hμ hover hc hθ hc' hf
  refine ⟨S, hs, hbound, dictionary_card_le hcard hs, ?_⟩
  intro Y hY
  rw [← charge_eq_I u k hW s μ c θ, add_assoc]
  refine transfer_risk_bound u k hW hW₀ s hY hw (by positivity) (fun y => ?_)
  rw [← add_assoc]
  exact hfin y

end Chowla.Entropy.Ordinary
