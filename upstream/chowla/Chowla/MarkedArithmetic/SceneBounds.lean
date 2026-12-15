module

public import Chowla.MarkedArithmetic.Bands
public import Chowla.Terminal.Limits
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

/-- Numerical conditions extracted from a terminal window, uniformly in all
data which may vary along a scene. -/
structure SceneBounds (D : Scene) (j : ℕ) : Prop where
  large : 100 ≤ log (R D.x)
  rad : 1 ≤ R D.x
  slots : (j:ℝ)+1 ≤ log (R D.x)
  inner : BandBounds D.S D.P D.P ((R D.x)^5)
  outer : BandBounds D.U D.P D.Q ((R D.x)^5)
  separate : Disjoint D.S D.U
  psave : exp (exp (log (R D.x))/log (R D.x)) ≤ D.P
  order : D.P ≤ D.Q
  width : D.Q ≤ D.h
  capQ : 2*(D.Q:ℝ) ≤ exp (exp (4*log (R D.x)))
  capH : (D.h:ℝ) ≤ exp (exp (4*log (R D.x)))
  volume : exp (exp (7*log (R D.x))) * D.Q ≤ D.X

lemma triangle_volume {r : ℝ} (hr : 100 ≤ r) :
    exp (7*r) + exp (2*r) ≤ exp (exp r) := by
  have h₁ : 7*r+1 ≤ exp r := by
    have he := add_one_le_exp (r/2)
    have h' := mul_self_le_mul_self (by linarith only [hr]) he
    rw [← exp_add,add_halves] at h'
    nlinarith only [h',hr]
  have h₂ := exp_le_exp.mpr (show 2*r ≤ 7*r by linarith)
  have h₃ := exp_le_exp.mpr h₁
  rw [exp_add] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (7*r)).le]

lemma prime_separation (w : D.Window a b B C) (hb : 1000000 ≤ b) :
    2*D.P ≤ D.Q := by
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hl := mul_le_mul_of_nonneg_right hb (zero_le_one.trans w.scale)
  suffices (2:ℝ)*D.P ≤ D.Q by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) hq,log_mul (by positivity) hp.ne']
  linarith only [hl,w.lowerQ,w.upperP,w.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma of_window (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (hr : 100 ≤ log (R D.x)) (hj : (j:ℝ)+1 ≤ log (R D.x))
    (ha : 1 ≤ a*log (R D.x)) (hB : B ≤ R D.x) (hC : C ≤ R D.x) :
    SceneBounds D j := by
  let R₀ := R D.x
  let r := log R₀
  have hR : 1 ≤ R₀ := w.scale
  have hR0 : 0 < R₀ := zero_lt_one.trans_le hR
  have hr0 : 0 < r := by change 100 ≤ r at hr; linarith only [hr]
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hP : 1 ≤ (D.P:ℝ) := by exact_mod_cast (show 1 ≤ D.P by have := w.posP; omega)
  have hH : 1 ≤ R₀^5 := one_le_pow₀ hR
  have hsep := prime_separation w hb
  have hpq : D.P ≤ D.Q := by omega
  have hlen : D.Q ≤ D.h := by
    have he := le_self_pow₀ (show 1 ≤ D.Q by have := w.posQ; omega)
      (show (20:ℕ) ≠ 0 by decide)
    exact he.trans w.length
  have hh : 0 < (D.h:ℝ) := hq.trans_le (Nat.cast_le.mpr hlen)
  have hnorm : R₀*R₀ = exp (2*r) := by
    rw [two_mul,exp_add]
    unfold r
    rw [exp_log hR0]
  have hlogQ : log D.Q ≤ exp (2*r) := by
    rw [← hnorm]
    exact w.upperQ.trans (mul_le_mul_of_nonneg_right hB hR0.le)
  have hlogH : log D.h ≤ exp (2*r) := by
    rw [← hnorm]
    exact w.upper.trans (mul_le_mul_of_nonneg_right hC hR0.le)
  refine ⟨hr,hR,hj,?_,?_,?_,?_,hpq,hlen,?_,?_,?_⟩
  · refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,?_,w.massP,hP,le_rfl,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp (w.primes hp)).1
  · refine ⟨fun p hp => (Law.mem_primes.mp hp).2,?_,w.massQ,hP,Nat.cast_le.mpr hpq,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp hp).1
  · apply disjoint_left.mpr
    intro p hp hq
    exact (Law.mem_primes.mp (w.primes hp)).1.2.not_ge
      (hsep.trans (Law.mem_primes.mp hq).1.1)

  · rw [exp_log hR0,← le_log_iff_exp_le hp]
    apply le_trans _ w.lowerP
    rw [div_le_iff₀ hr0]
    linarith only [mul_le_mul_of_nonneg_left ha hR0.le]
  · rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) hq.ne']
    have he : exp (2*r) + 1 ≤ exp (4*r) := by
      have h0 : 1 ≤ exp (2*r) := one_le_exp_iff.mpr (by positivity)
      have h1 : 2 ≤ exp (2*r) := by change 100 ≤ r at hr; linarith only [add_one_le_exp (2*r),hr]
      rw [show 4*r=2*r+2*r by ring,exp_add]
      linarith only [h0,mul_le_mul_of_nonneg_right h1 (exp_pos (2*r)).le]
    change log 2+log D.Q ≤ exp (4*r)
    linarith only [he,hlogQ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [← log_le_iff_le_exp hh]
    exact hlogH.trans (exp_le_exp.mpr (by change 2*r ≤ 4*r; linarith))
  · apply le_trans _ (Nat.le_ceil D.x)
    have hx := w.large
    rw [← log_le_log_iff (by positivity) (by linarith only [hx]),log_mul
      (by positivity) hq.ne',log_exp]
    have hX : exp (exp r) = log D.x := by
      unfold r R₀
      rw [exp_log hR0]
      exact exp_log (log_pos hx)
    rw [← hX]
    exact (add_le_add le_rfl hlogQ).trans (triangle_volume hr)

theorem scene_bounds (ha : 0 < a) (hb : 1000000 ≤ b) (_hB : b ≤ B)
    (_hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, SceneBounds D j := by
  filter_upwards [window,log_rad_tendsto.eventually_ge_atTop 100,
    log_rad_tendsto.eventually_ge_atTop ((j:ℝ)+1),
    (log_rad_tendsto.const_mul_atTop ha).eventually_ge_atTop 1,
    rad_tendsto.eventually_ge_atTop B,rad_tendsto.eventually_ge_atTop C] with D hw hr hj h₁ h₂ h₃
  exact of_window hw.1 hb hr hj h₁ h₂ h₃

end Chowla.MarkedArithmetic
