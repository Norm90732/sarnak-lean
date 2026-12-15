module

public import Chowla.Divisors.Thresholds
public import Chowla.Divisors.Room
public import Chowla.Divisors.Truncation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

variable {D Q : ℕ} {γ δ x : ℝ} {S : Finset ℕ}

lemma Ready.tilt (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) :
    0 < mass (family Q D (order x) S) ∧
      log (1 / mass (family Q D (order x) S)) ≤ (log Q)^(1/5:ℝ) * x := by
  have hm := H.mpos
  have hD := H.Dpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have hlog := log_pos hQ1
  have hlo := elementary_lower S H.mpos (H.supply.1.trans hs)
    (fun p hp => (R.small p hp).2.2.2.1)
  have he := hlo.trans R.mass_lower
  have hμ : 0 < mass (family Q D (order x) S) := by
    by_contra! h
    have h' := mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ 16*D*log Q by positivity) h
    exact (not_lt.mpr (he.trans h')) (by positivity)
  refine ⟨hμ,(log_le_log (by positivity) ?_).trans (H.allowance hQ hx)⟩
  rw [div_le_iff₀ hμ]
  rw [inv_pow,← one_div,div_le_iff₀ (by positivity)] at he
  exact he.trans (le_of_eq (by ring))

lemma Ready.bounds (H : Ready D γ δ x)
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs : slope*x ≤ mass S) (hs' : mass S ≤ slope*x+1) :
    Bounds (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      Q D (order x) (lower x γ) (upper x γ) (γ*x) (exp (2*x)) (bot x γ) (top x γ) where
  qpos := R.qpos
  span _d hd := (R.output hd).1
  tagged _d hd := (R.output hd).2
  sep := R.sep
  mpos := H.mpos
  tpos := mul_pos H.gpos H.xpos
  zpos := exp_pos _
  ulo := (exp_pos _).le
  jlo := H.left.2.trans hs
  lhi := (add_le_add hs' le_rfl).trans H.right.1
  vhi := H.upper_cap

lemma Ready.tiny (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q))
    (R : Room Q D (order x) (ceilingPrime (order x)) S)
    (hs' : mass S ≤ slope*x+1) :
    Tiny (family Q D (order x) S) S (sector Q (ceilingPrime (order x)))
      (order x) (lower x γ) (γ*x) (exp (2*x)) (bot x γ) δ := by
  have hs := hs'.trans H.supply.2.1
  refine ⟨H.dpos.le, H.freq_cap hs,H.extra_cap ?_,?_⟩
  · have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    rw [hx,exp_log (log_pos hQ1)]
    apply mass_le_harmonic
    intro r hr
    obtain ⟨hr₁,hr₂⟩ := mem_filter.mp hr
    exact ⟨hr₂.pos,(mem_Ioc.mp hr₁).2⟩
  · have h0 : 0 ≤ bot x γ := (exp_pos _).le
    have hm := mass_nonneg S
    have hμ := mass_nonneg (family Q D (order x) S)
    have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
    have hlog := log_pos hQ1
    have h1 := mul_le_mul_of_nonneg_left R.mass_lower h0
    have h2 := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hs (show 0 ≤ (order x:ℝ) by positivity)) (lower x γ)
    have h3 := mul_le_mul h1 h2 (by positivity) (by positivity)
    apply h3.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (H.rare_cap hQ hx) hμ)
    exact le_of_eq (by ring)

end Chowla.Divisors
