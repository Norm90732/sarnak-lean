module

public import Chowla.Direct.Freeze
public import Chowla.Ladder.Windows

/-! # Simultaneous quantitative estimates for a fixed source -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real Filter
open scoped Classical

namespace Chowla.Direct

/-- Both kinds of prime bands and the detector can use the same source.
Only the precision in the last estimate is allowed to grow. -/
structure SourceBounds (s : ℕ) (A : Wave.Source) : Prop where
  atomNet : ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
    Raise.AtomNet A.system h η (C * size h η)
  gram : Gram.PolyNet A.system
  ladder : Ladder.Nets A.system
  direct : ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, (C:ℝ) ≤ p → ∀ M : ℕ, 0 < M →
    Extract.Direct A.integer (s + 1) M (exp (-p)) (exp (-((p + C) ^ C)))

theorem LogCodes.ladderNets {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    (hc : LogCodes v) (hA : A.tests = Set.range v) :
    Ladder.Nets A.system := by
  obtain ⟨C,hC,hnet⟩ := hc.atomNet hA
  refine ⟨4 + 6*C, by positivity, ?_⟩
  have hlog : Tendsto (fun h : ℕ => log h) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 1] with m hm hl
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0:ℝ) < m := zero_lt_one.trans_le hm1
  have hη : 0 < 1 / (m:ℝ) := by positivity
  have hη1 : 1 / (m:ℝ) ≤ 1 := by rw [div_le_iff₀ hm0, one_mul]; exact hm1
  refine Gram.loose_of_atom A.relative (hnet m hm _ hη hη1) hη.le ?_
  have hu := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
  simp only [size, one_div, inv_inv]
  nlinarith

/-- All uncut tests have a single complexity budget. The direct
estimate is therefore uniform at every sufficiently high precision. -/
theorem source_bounds_of_codes {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}
    {s c : ℕ} (hs : 1 ≤ s) (hc : LogCodes v) (hA : A.tests = Set.range v)
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ u ∈ A.tests, CyclicWitness s c p u) :
    SourceBounds s A := by
  refine ⟨hc.atomNet hA, hc.polyNet hA, hc.ladderNets hA, ?_⟩
  obtain ⟨B,hB,hd⟩ := exists_source_direct s hs c
  let C := max B ⌈q⌉₊
  have hBC : B ≤ C := le_max_left _ _
  have hqC : q ≤ (C : ℝ) := (Nat.le_ceil q).trans (Nat.cast_le.mpr (le_max_right _ _))
  refine ⟨C,hB.trans hBC,?_⟩
  intro p hp M hM F U hF hU hcor
  have hp0 : 0 ≤ p := (Nat.cast_nonneg C).trans hp
  refine (exp_le_exp.mpr (neg_le_neg ?_)).trans
    (hd p hp0 A (hw p (hqC.trans hp)) M hM F U hF hU hcor)
  have h1 : 1 ≤ p + (B:ℝ) :=
    (show (1:ℝ) ≤ B by exact_mod_cast (show 1 ≤ B by omega)).trans
      (le_add_of_nonneg_left hp0)
  exact (pow_le_pow_right₀ h1 hBC).trans
    (pow_le_pow_left₀ (by positivity) (add_le_add_right (Nat.cast_le.mpr hBC) _) _)

theorem ModelFamily.source_bounds {ι : Type*} [Fintype ι] {T : ι → ModelFamily}
    {s c : ℕ} (hs : 1 ≤ s) (D : ModelFamily.Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a))
    (q : ℝ) (hw : ∀ p : ℝ, q ≤ p → ∀ i, ∀ a : (T i).Observable, ∀ x,
      CyclicWitness s c p ((T i).word a x)) :
    SourceBounds s (ModelFamily.source T D) := by
  apply source_bounds_of_codes (c := c) hs (ModelFamily.source_codes D hc) rfl q
  rintro p hp _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact hw p hp i a.val x

end Chowla.Direct
