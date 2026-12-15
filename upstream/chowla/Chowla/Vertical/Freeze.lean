module

public import Chowla.Vertical.Progression
public import Chowla.Vertical.Mean
import Mathlib.Tactic.Linarith

/-! # A significant frozen discrepancy on a single long progression -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]
  (A : IsometricCircleAction X) {N Q p J : ℕ} {b : Fin p} {F : ℕ → X → ℂ}

theorem freeze (hp : p ≤ N) (hf : Allowed N Q dist F)
    (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ) (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (f : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a + q*t < length N b) ∧
      LipschitzWith (Q:ℝ≥0) f ∧ (∀ y, ‖f y‖ ≤ 1) ∧
      δ/4 ≤ ‖𝔼 t ∈ range M, (f (h (a+q*t)) - avg A f (h (a+q*t)))‖ := by
  let n (i : ℕ) := b.val + p*i
  let g (i : ℕ) := (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re
  have h₁ (i : ℕ) (hi : i < length N b) : g i ≤ 2 := by
    have hb := hf.1 (n i) (lt_length.mp hi)
    have h₂ := (Complex.abs_re_le_norm _).trans (avg_norm A hb (h i))
    have h₃ := (Complex.re_le_norm _).trans (hb (h i))
    unfold g
    linarith only [(abs_le.mp h₂).1,h₃]
  have h₂ : δ ≤ 𝔼 i ∈ range (length N b), g i := by
    simp only [g,expect_sub_distrib]
    exact hc
  have hl := fun i hi => allowed_lip hf (n:=n i) (lt_length.mp hi)
  obtain ⟨hb,q,hq,hq',c,ht,he⟩ := hf
  obtain ⟨a,M,hM,hsize,hsub,ha⟩ :=
    cell_progression b hJ hq c ht (length_pos hp b) g hδ h₁ h₂
  let f := F (n a)
  have ha' : a < length N b := by simpa using (hsub 0 hM).1
  refine ⟨a,M,q,f,hM,hq,hq',hsize,fun t ht => (hsub t ht).1,hl a ha',
    hb (n a) (lt_length.mp ha'),?_⟩
  let v := fun t => f (h (a+q*t)) - avg A f (h (a+q*t))
  have hdiff (t : ℕ) (ht : t ∈ range M) : g (a+q*t) ≤ (v t).re + δ/4 := by
    let i := a + q*t
    obtain ⟨hi,hi'⟩ := hsub t (mem_range.mp ht)
    have hn := lt_length.mp hi
    have hn' := lt_length.mp ha'
    have hmod : n i % q = n a % q := by
      dsimp [n,i]
      rw [Nat.add_mod, Nat.mul_mod p, Nat.add_mul_mod_self_left, ← Nat.mul_mod, ← Nat.add_mod]
    have hclose (y : X) : ‖F (n i) y - f y‖ ≤ δ/8 := by
      have hx := he (n i) hn (n a) hn' (congrArg Prod.fst hi') hmod y y
      rw [dist_self, add_zero] at hx
      have hw := grid_width hJ hn hn' (congrArg (fun w => w.2.1) hi')
      refine hx.trans ((mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)).trans ?_)
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (Nat.cast_pos.mpr hJ)]
      linarith
    have hclose' := avg_sub_le A (hl i hi).continuous (hl a ha').continuous
      (x := h i) (y := h i) (fun t => hclose (A.act t (h i)))
    have h₃ := (Complex.abs_re_le_norm _).trans hclose'
    have h₄ := (Complex.abs_re_le_norm _).trans (hclose (h i))
    simp only [Complex.sub_re] at h₃ h₄
    change (F (n i) (h i)).re - (avg A (F (n i)) (h i)).re ≤
      (f (h i) - avg A f (h i)).re + δ/4
    rw [Complex.sub_re]
    unfold f at *
    linarith only [(abs_le.mp h₃).1, (abs_le.mp h₄).2]
  have hmean := ha.trans (expect_le_expect hdiff)
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hM.ne')] at hmean
  refine le_trans ?_ (Complex.re_le_norm (𝔼 t ∈ range M, v t))
  rw [Complex.re_expect]
  linarith

end Chowla.Vertical
