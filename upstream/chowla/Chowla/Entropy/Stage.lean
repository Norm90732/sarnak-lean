module

public import Chowla.Entropy.Cut
public import Chowla.Entropy.Paired
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # One step of row compression

At fixed bins the public labels determine the incidence weights.
The input readings are arbitrary functions of the row messages.
The retained subset is fixed simultaneously for all samples and targets.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

section Numerical

variable {D : Type*} [Fintype D]

/-- Control the information charge by the upper bound on the ratio dH/N.
The previous weight cap cancels the normalization of the message cost. -/
theorem charge_bound_of_window (η step : D → ℝ) {N H B₀ R β ρ θ L : ℝ}
    (hη : ∀ d, 0 ≤ η d) (hnorm : ∑ d, η d = 1)
    (hN : 0 < N) (hB : 0 < B₀)
    (hR : 0 ≤ R) (hb : 0 ≤ β) (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hwin : ∀ d, step d * H / N ≤ L) :
    (∑ d, η d * step d / N * B₀ * R * β * (H * ρ / B₀)) / θ ≤ L * β * ρ * R / θ := by
  refine div_le_div_of_nonneg_right ?_ hθ.le
  calc
    _ = ∑ d, η d * (step d * H / N * β * ρ * R) := by
      refine sum_congr rfl fun d _ => ?_
      field_simp
    _ ≤ ∑ d, η d * (L * β * ρ * R) :=
      sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hwin d) hb) hρ) hR) (hη d)
    _ = _ := by rw [← sum_mul, hnorm, one_mul]

end Numerical

variable {B Ω D V : Type*} [Fintype B] [Fintype Ω] [Fintype D] [Fintype V]
  [DecidableEq B] [DecidableEq Ω] [DecidableEq D]
  {M : B → D → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  (u : Cut) (k : ℕ)

/-- One deterministic subset of the messages gives a bounded dictionary
and the stated root mean square error for every bounded target. -/
def StageOutput (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ) : Prop :=
  ∃ S : Finset D, (S.card : ℝ) * C ≤ θ * (Fintype.card D * C) ∧
    (∀ word ∈ dictionary (labelMass u k W s) w A f S, ∀ v, |word v| ≤ 1) ∧
    ((dictionary (labelMass u k W s) w A f S).card : ℝ) ≤
      Fintype.card B * Real.exp (θ * (Fintype.card D * C)) ∧
    ∀ Y : V → Obs, (∀ v, Bdd (Y v)) →
      √(singleRisk u k W s w Y (decoded (labelMass u k W s) w A f S)) ≤
        √(risk u k W s w Y (readRows A f)) + 2*√β + √(√(8 * J))

/-- Sparse row intersections turn pointwise weight bounds into an
information estimate. The ambient law may be a subprobability. -/
theorem sparse_contraction
    (W : Obs) (s : ℕ → ℕ → B × Ω) (w : B → V → D → ℝ) (κ : D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (C θ β J : ℝ)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hw : ∀ b v d, 0 ≤ w b v d)
    (hmass : I u k (fun X n => W X n * ∑ v, rowMass (w (s X n).1 v)) ≤ 1)
    (hb : 0 ≤ β) (hβ : ∀ b v d, post (w b v) d ≤ β)
    (hκ : ∀ d, 0 ≤ κ d) (hcap : ∀ b v d, w b v d ≤ κ d)
    (hs : SingleIntersections w)
    (hC : 0 ≤ C) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp C)
    (hf : ∀ b v d x, |f b v d x| ≤ 1)
    (hJ : (∑ d, κ d * β * C) / θ ≤ J) :
    StageOutput u k W s w A f C θ β J := by
  obtain ⟨S, hcost, _, hd, herr⟩ :=
    cut_contraction_with_overlap_bound u k W s w (fun _ d => κ d * β) A f (fun _ => C)
      θ β hW hW₀ hw hmass hb hβ (fun _ d => mul_nonneg (hκ d) hb)
      (hs.overlap_le hκ hcap hw hb hβ) (fun _ => hC) hθ hcard hf
  simp only [sum_const, card_univ, nsmul_eq_mul] at hcost hd
  refine ⟨S, hcost, (fun _ h => abs_le_one_of_mem_dictionary
    (labelMass_nonneg u k hW hW₀ s) hw hf h), hd, ?_⟩
  intro Y hY
  refine (herr Y hY).trans (add_le_add le_rfl (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left ?_ (by positivity)))))
  rw [I_mul_const u k hW]
  refine le_trans (div_le_div_of_nonneg_right ?_ hθ.le) hJ
  exact mul_le_of_le_one_left (sum_nonneg fun d _ => mul_nonneg (mul_nonneg (hκ d) hb) hC) hWnorm

end Chowla.Entropy.Ordinary
