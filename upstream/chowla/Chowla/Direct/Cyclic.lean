module

public import Chowla.Direct.Weighted

/-! # Using a high-moment detector with an ambient cyclic cube estimate -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {D M : ℕ} [NeZero D] [NeZero M]

/-- Zero extension via canonical nonnegative representatives. -/
noncomputable def padded (D M : ℕ) (v : ℤ → ℂ) (x : ZMod D) : ℂ :=
  if x.val < M then v (x.val : ℤ) else 0

omit [NeZero M] in
theorem padded_eq_imageExtension (hMD : 2 * M ≤ D) (v : ℤ → ℂ) :
    padded D M v = imageExtension (integerCyclicMap D) (Finset.Ico 0 (M : ℤ)) v := by
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  have hv (y : ℤ) (hy : y ∈ Finset.Ico 0 (M : ℤ)) :
      (((integerCyclicMap D y).val : ℕ) : ℤ) = y := by
    obtain ⟨hy0, hyM⟩ := Finset.mem_Ico.mp hy
    change (((y : ZMod D).val : ℕ) : ℤ) = y
    rw [ZMod.val_intCast, Int.emod_eq_of_lt hy0 (by omega)]
  funext x
  by_cases h : x.val < M
  · have hx : (x.val : ℤ) ∈ Finset.Ico 0 (M : ℤ) := Finset.mem_Ico.mpr (by omega)
    have he := imageExtension_apply hφ.injOn v hx
    have he' : integerCyclicMap D (x.val : ℤ) = x := by
      change ((x.val : ℤ) : ZMod D) = x
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [he'] at he
    rw [padded, ite_eq_left h, he]
  · rw [padded, ite_eq_right h]
    symm
    apply imageExtension_eq_zero
    rintro ⟨y,hy,rfl⟩
    have := hv y hy
    have := (Finset.mem_Ico.mp hy).2
    omega

/-- Comparison with a cube average on any sufficiently large cyclic group. -/
theorem density_mul_norm_le_padded (hMD : 2 * M ≤ D) (s : ℕ) (v : ℤ → ℂ) :
    ((M : ℝ) / D) * finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤
      gowersNorm (s + 1) (padded D M v) := by
  rw [padded_eq_imageExtension hMD]
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hφ := integerInterval_reflectsPairSums D 0 M (by omega)
  simpa using density_mul_finiteSupportGowersNorm_le s _ _ hQ hφ v

/-- The weighted direct proof can end with a cyclic Gowers norm.
No compatibility between the period q and the modulus D is required. -/
theorem exists_weighted_cyclic_transfer (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ u : ℤ → ℂ, CyclicWitness d c p u → (∀ x, ‖u x‖ ≤ 1) →
      ∀ (q : ℕ) [NeZero q] (w : ZMod q → ℂ) (B : ℝ),
      (∀ j, ‖w j‖ ≤ 1) → (∑ j, ‖w j‖) ≤ Real.exp B →
      ∀ (D M : ℕ) [NeZero D] [NeZero M] (a b : ℕ), 2 * M ≤ D → a ≤ b → b ≤ M →
      ∀ (v : ℤ → ℂ) (A ε : ℝ) (k : ℕ), 1 ≤ A → 0 ≤ ε →
      (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (d + 1) + k)) ≤
        ε ^ (2 ^ (d + 1)) * A ^ k →
      A * Real.exp (-p) + ε ^ (2 ^ (d + 1)) ≤ ‖finiteCorrelation (Finset.Ico 0 (M : ℤ)) v
        (fun x => u x * finiteIndicator (Finset.Ico (a : ℤ) (b : ℤ)) x * w (x : ZMod q))‖ →
      ((M : ℝ) / D) * (A * Real.exp (-((p + C) ^ C + B)) - 2 * ε) ≤
        gowersNorm (d + 1) (padded D M v) := by
  obtain ⟨C, hC, hdet⟩ := exists_weighted_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp u hu hunit q _ w B hw hB D M _ _ a b hMD hab hb v A ε k hA hε hm hc
  have hh := hdet p hp u hu hunit q w B hw hB M a b hab hb v A ε k hA hε hm hc
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hh)
    (by positivity : 0 ≤ (M : ℝ) / D)).trans (density_mul_norm_le_padded hMD d v)

end Chowla.Direct
