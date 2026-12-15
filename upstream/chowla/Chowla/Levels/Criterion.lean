module

public import Chowla.Levels.Walk
public import Chowla.Levels.Schedule

/-! # Applying the finite walk with the estimates of §§A.17–A.18

The final criterion takes the local raising error in the form exp(-z/2)
and the upper-end estimate in the form C exp(-√R). It proves the initial
bound uniformly over the choice of the test. It does not require a bound
at any intermediate level or assume that a move raises the score.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

namespace Large

variable {J : ℕ} {t : ℝ} (h : Large J t)
include h

theorem sqrt_height : Real.sqrt (t ^ 100) = t ^ 50 := by
  rw [show (100:ℕ) = 50 * 2 by decide, pow_mul, Real.sqrt_sq (pow_nonneg h.t_pos.le _)]

/-- The terminal exponential saving absorbs the implied constant and
the inverse of the smallest possible score divisor. -/
theorem terminal_le {R C : ℝ} (hR : t ^ 100 ≤ R) (hC : C ≤ t) :
    C * Real.exp (-Real.sqrt R) ≤ 10 * ((schedule J t).q / 2) ^ J := by
  have ht := h.t_pos
  have hq := h.regular.q_pos
  have hj := h.depth_pos
  have h₁ : 2 * t ≤ Real.sqrt R := by
    calc
      _ ≤ t ^ 2 := by nlinarith [h.t_bound]
      _ ≤ t ^ 50 := pow_le_pow_right₀ h.t_one (by decide)
      _ = _ := h.sqrt_height.symm
      _ ≤ _ := Real.sqrt_le_sqrt hR
  have h₂ : t / (3200 * (J : ℝ) ^ 2) ≤ t := by
    apply div_le_self ht.le
    linarith [one_le_pow₀ h.depth_one (n := 2)]
  have h₃ : (2 / (schedule J t).q) ^ J ≤ Real.exp t := by
    have hh := h.power_upper.trans_le (Real.exp_le_exp.mpr h₂)
    linarith [show 0 ≤ (2 / (schedule J t).q) ^ J by positivity]
  calc
    _ ≤ Real.exp t * Real.exp (-Real.sqrt R) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
    _ ≤ Real.exp (-t) := by rw [← Real.exp_add, Real.exp_le_exp]; linarith
    _ ≤ ((schedule J t).q / 2) ^ J := by
      rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
      calc
        1 = ((schedule J t).q / 2) ^ J * (2 / (schedule J t).q) ^ J := by
          rw [← mul_pow, div_mul_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0), div_self hq.ne', one_pow]
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)

end Large

namespace System

variable {T : Type*} [SMul ℝ T] [Sub T] (M : System T)

/-- The local hypotheses in the notation of the manuscript. In the complex
setting the absolute error of the real part in the second summand is
bounded by the absolute error of the full pairing. -/
structure Estimates (J : ℕ) (δ z R C : ℝ) : Prop extends M.Rules (δ ^ 10) where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test j r k a →
    ∃ c : T, M.test (j+1) (r + 2 * δ ^ 10) (2*k) c ∧
      |M.size c ^ 2 - M.size (M.U a) ^ 2| +
      |M.cross a (M.U c) - M.size (M.U a) ^ 2| +
      max 0 (M.size (M.U c) ^ 2 - M.size (M.U a) ^ 2) ≤ Real.exp (-z / 2)
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test 0 r k a →
    M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ Real.exp (Real.sqrt z) → M.test J r k a →
    M.size a ≤ 1 → M.pair J a ≤ C * Real.exp (-Real.sqrt R)

namespace Estimates

variable {M : System T} {J : ℕ} {δ z R C : ℝ}

/-- Translate the analytic estimates to the exact scales of the walk. -/
theorem inputs (H : M.Estimates J δ z R C) (h : Large J (1 / δ))
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ) :
    M.Inputs (schedule J (1 / δ)) := by
  let p := schedule J (1 / δ)
  have hw : p.ξ = δ ^ 10 := by simp [p, schedule]
  have hk : p.K = Real.exp (Real.sqrt z) := by rw [hz, h.sqrt_height]; rfl
  have he : Real.exp (-z / 2) = p.ε ^ 2 := by
    change Real.exp (-z / 2) = Real.exp (-((1 / δ) ^ 100 / 4)) ^ 2
    rw [← Real.exp_nat_mul, hz]
    congr 1
    push_cast
    ring
  refine { toRules := ?_, raise := ?_, low := ?_, terminal := ?_ }
  · change M.Rules p.ξ
    rw [hw]
    exact H.toRules
  · intro j r k a hj hj' hr hr' hk₀ hk' ha
    obtain ⟨c,hc,e⟩ := H.raise hj hj' hr hr' hk₀ (hk'.trans_eq hk) ha
    refine ⟨c, ?_, RaiseBound.of_sum (e.trans_eq he)⟩
    change M.test (j+1) (r + 2 * p.ξ) (2*k) c
    rw [hw]
    exact hc
  · intro r k a hr hr' hk₀ hk' ha
    exact H.low hr hr' hk₀ (hk'.trans_eq hk) ha
  · intro r k a hr hr' hk₀ hk' ha hu
    exact (H.terminal hr hr' hk₀ (hk'.trans_eq hk) ha hu).trans
      (h.terminal_le (hz.symm.le.trans hR) hC)

/-- The normalized starting test of §A.18 cannot attain δ/8. -/
theorem normalized (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {a : T} (ha : M.test 1 2 1 a) (hu : M.size a ≤ 1) :
    M.pair 1 a < δ / 8 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).normalized h.regular ha hu

/-- Finite form of the contradiction at level one, before dividing D by four. -/
theorem initial (H : M.Estimates J δ z R C)
    (hJ : 2 ≤ J) (hδ : (100000 * (J : ℝ) ^ 3) ^ 2 ≤ 1 / δ)
    (hz : z = (1 / δ) ^ 100) (hR : z ≤ R) (hC : C ≤ 1 / δ)
    {d : T} (hd : M.test 1 2 1 d) (hu : M.size d ≤ 4) :
    M.pair 1 d < δ / 2 := by
  have h : Large J (1 / δ) := ⟨hJ, hδ⟩
  simpa only [schedule, one_div, inv_inv] using
    (H.inputs h hz hR hC).initial h.regular hd hu

end Estimates
end System
end Chowla.Levels

