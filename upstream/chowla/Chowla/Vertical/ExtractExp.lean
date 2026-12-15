module

public import Chowla.Vertical.Extract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Explicit costs for the local circle extraction -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

namespace Budget

variable {x y : ℝ}

theorem mesh {Q : ℕ} (hx : 3 ≤ x) (hQ : (Q:ℝ) ≤ x) :
    ∃ J : ℕ, 0 < J ∧ 8*(Q:ℝ) ≤ x⁻¹*J ∧ (J:ℝ) ≤ x^4 := by
  have hp : 0 < x := by linarith
  let J := ⌈8*x^2⌉₊
  have hJ : 8*x^2 ≤ (J:ℝ) := Nat.le_ceil _
  refine ⟨J, Nat.cast_pos.mp ((show 0 < 8*x^2 by positivity).trans_le hJ), ?_, ?_⟩
  · rw [← div_eq_inv_mul, le_div_iff₀ hp]
    apply le_trans _ hJ
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ (by norm_num)) hp.le
  · have h₂ : 9 ≤ x^2 := by nlinarith
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*x^2)).le.trans ?_
    nlinarith only [h₂,mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]

theorem cutoff (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    cap y (x⁻¹/4/2) ≤ x^19 := by
  have hp : 0 < x := by linarith
  have h₂ : 9 ≤ x^2 := by nlinarith
  have h₁ : y + 1 ≤ x^3 := by
    nlinarith only [h,h₂,mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h₃ : (x⁻¹/4/2)⁻¹ ≤ x^3 := by
    rw [inv_div, div_div_eq_mul_div, div_inv_eq_mul]
    nlinarith only [mul_le_mul_of_nonneg_left h₂ hp.le,hp]
  rw [cap, div_eq_mul_inv, ← inv_pow]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
    (pow_le_pow_left₀ (by positivity) h₃ 3) (by positivity) (by positivity)) le_rfl).trans ?_
  have h₄ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (show 0 ≤ 18 by decide)
  rw [pow_zero] at h₄
  nlinarith only [h₄,mul_le_mul_of_nonneg_right hx (pow_nonneg hp.le 18)]

theorem bias (hx : 3 ≤ x) (hy : 0 ≤ y) (h : y ≤ x^2) :
    (x^41)⁻¹ ≤ (x⁻¹/4)/(2 * (cap y (x⁻¹/4/2))^2) := by
  have hp : 0 < x := by linarith
  have hc := cap_pos hy (by positivity : 0 < x⁻¹/4/2)
  have h₂ : 8 ≤ x^2 := by nlinarith
  rw [div_div]
  have ht : 4 * (2*(cap y (x⁻¹/4/2))^2) ≤ x^40 := calc
    _ = 8 * (cap y (x⁻¹/4/2))^2 := by ring
    _ ≤ x^2 * (x^19)^2 :=
      mul_le_mul h₂ (pow_le_pow_left₀ hc.le (cutoff hx hy h) _) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  refine le_trans ?_ (div_le_div_of_nonneg_left (inv_nonneg.mpr hp.le) (by positivity) ht)
  exact le_of_eq (by field_simp)

theorem length_cost (hx : 3 ≤ x) {Q J q M H T : ℕ} (hQ : (Q:ℝ) ≤ x)
    (hJ : (J:ℝ) ≤ x^4) (hq : q ≤ Q) (hH : H ≤ T)
    (hs : x⁻¹*T ≤ 4 * (Q:ℝ) * J * q * M) :
    (x^41)⁻¹ * H ≤ M := by
  have hp : 0 < x := by linarith
  have h₂ : 4 ≤ x^2 := by nlinarith
  have ht : 4 * (Q:ℝ) * J * q ≤ x^40 := calc
    _ ≤ x^2 * x * x^4 * x :=
      mul_le_mul (mul_le_mul (mul_le_mul h₂ hQ (by positivity) (sq_nonneg _))
        hJ (by positivity) (by positivity)) ((Nat.cast_le.mpr hq).trans hQ)
          (by positivity) (by positivity)
    _ = x^8 := by ring
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have hm := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (inv_nonneg.mpr hp.le)).trans
    (hs.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)))
  rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]
  rw [← div_eq_inv_mul, div_le_iff₀ hp] at hm
  exact hm.trans_eq (by ring)

end Budget


open LocalSieve Minimax LocalLift Real

variable {X : Type*} [PseudoMetricSpace X]

/-- All three losses are bounded by a factor of exp(41 r), including
the length lost at the freezing step. -/
theorem extract_exp (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) (H : ℕ) (hH : H ≤ length N b)
    {r : ℝ} (hr : 2 ≤ r) (hQ : (Q:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp r)
    (hc : exp (-r) ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      exp (-(41*r)) * H ≤ M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ exp (41*r) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      exp (-(41*r)) ≤ ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  have hx : 3 ≤ exp r := by linarith only [hr,Real.add_one_le_exp r]
  have hy := mul_nonneg (Nat.cast_nonneg Q) D.coe_nonneg
  have hprod : (Q:ℝ)*D ≤ (exp r)^2 := (mul_le_mul hQ hD D.coe_nonneg
    (exp_nonneg r)).trans_eq (sq _).symm
  obtain ⟨J,hJ,hgrid,hJ'⟩ := Budget.mesh hx hQ
  rw [exp_neg] at hc
  obtain ⟨a,M,q,k,v,hM,hq,hq',hs,hi,hk,hw,hl,hu,hv,hb⟩ :=
    extract A hd hp hf h (inv_pos.mpr (exp_pos r)) hJ hgrid hc
  have he : exp (41*r) = (exp r)^41 := by simpa using Real.exp_nat_mul r 41
  rw [exp_neg,he]
  exact ⟨a,M,q,k,v,hM,hq,hq',Budget.length_cost hx hQ hJ' hq' hH hs,hi,hk,
    hw.trans ((Budget.cutoff hx hy hprod).trans (pow_le_pow_right₀ (by linarith) (by decide))),
    hl,hu,hv,(Budget.bias hx hy hprod).trans hb⟩

end Chowla.Vertical
