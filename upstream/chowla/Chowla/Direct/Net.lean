module

public import Chowla.Direct.Dictionary
public import Chowla.Gram.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Orbit labels give the dictionaries for the two prime bands -/

@[expose] public section
set_option autoImplicit false
open Real Filter
open Chowla.Levels Chowla.Raise

namespace Chowla.Direct

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- One can take the exponent two at every fixed positive mesh. -/
theorem LogCodes.polyNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Gram.PolyNet A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨A.relative, fun η hη => ⟨2, ?_⟩⟩
  let ε := min η 1
  have hε : 0 < ε := lt_min hη zero_lt_one
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (2 * C),
    hlog.eventually_ge_atTop (1 + log (1/ε))] with h hh hL hE
  obtain ⟨D,hD,hn,hm,ha⟩ := hnet h hh ε hε (min_le_right _ _)
  refine ⟨D,hD,hn.trans ?_,hm,?_⟩
  · have hsize : size h ε ≤ 2 * log h := by unfold size; linarith
    have hpos : 0 ≤ log (h : ℝ) := by linarith
    refine (mul_le_mul_of_nonneg_left hsize hC.le).trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hL hpos]
  · intro a h
    obtain ⟨b,hb,hclose⟩ := ha a h
    exact ⟨b,hb,fun i hi => (hclose i hi).trans (min_le_left _ _)⟩

/-- The mesh can also shrink as the reciprocal of any permitted entropy
budget R. The single explicit condition describes the required room. -/
theorem LogCodes.smallNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ) (R : ℝ), 2 ≤ h → 1 ≤ R →
      C * (1 + log h + log R) ≤ R → Gram.SmallNet A.system h R := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 2*C, by positivity, ?_⟩
  intro h R hh hR hhR
  have hr : 0 < R := zero_lt_one.trans_le hR
  have hε : 0 < 1 / R := by positivity
  have hε1 : 1 / R ≤ 1 := by rw [div_le_iff₀ hr]; simpa
  refine Gram.small_of_atom A.relative (hnet h hh _ hε hε1) hε.le ?_ le_rfl
  have hu := one_le_size hh hε hε1
  have hl := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
  simp only [size, one_div, inv_inv] at hu ⊢
  linarith only [hu, hl, hhR]

theorem Family.polyNet {ι : Type*} [Fintype ι] (W : ι → Family)
    (hc : ∀ i, LogCodes (W i).word) : Gram.PolyNet (Family.source W).system :=
  (Family.logCodes W hc).polyNet rfl

end Chowla.Direct
