module

public import Chowla.Extract.Swap
public import Chowla.Direct.Unit

/-! # Centered lifts of zero-extended words and their residue classes -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.LinearForms

namespace Chowla.Witness

variable {N L p a M : ℕ} {f : ℤ → ℂ}

/-- The sequence along one residue class, on all integers. -/
def strand (p a : ℕ) (f : ℤ → ℂ) (i : ℤ) : ℂ := f (a + p * i)

/-- Use the centered representative also at negative shifts. -/
def placed (L : ℕ) (f : ℤ → ℂ) (x : ZMod L) : ℂ := f x.valMinAbs

theorem support_derivative (hf : Supported N f) (h : ℤ) :
    Supported N (multiplicativeDerivative f h) := by
  intro x hx
  simp [multiplicativeDerivative, hf x hx]

theorem strand_lower (ha : a < p) {i : ℤ} (hi : 0 ≤ (a : ℤ) + p * i) : 0 ≤ i := by
  by_contra hn
  have h := mul_le_mul_of_nonneg_left (show i ≤ -1 by omega) (Int.natCast_nonneg p)
  rw [mul_neg_one] at h
  omega

theorem support_strand (hf : Supported N f) (ha : a < p) (hm : N ≤ a + p * M) :
    Supported M (strand p a f) := by
  intro i hi
  apply hf
  intro he
  obtain ⟨h₁, h₂⟩ := Finset.mem_Ico.mp he
  apply hi
  apply Finset.mem_Ico.mpr
  refine ⟨strand_lower ha h₁, ?_⟩
  by_contra! hle
  have h := mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg p)
  have he' : (N : ℤ) ≤ (a : ℤ) + p * (M : ℤ) := by exact_mod_cast hm
  exact not_le_of_gt h₂ (he'.trans (add_le_add le_rfl h))

theorem strand_supported (hf : Supported N f) (ha : a < p) :
    Supported N (strand p a f) :=
  support_strand hf ha ((Nat.le_mul_of_pos_left N (by omega : 0 < p)).trans (Nat.le_add_left _ _))

theorem strand_derivative (f : ℤ → ℂ) (p a : ℕ) (t : ℤ) :
    strand p a (multiplicativeDerivative f (p * t)) =
      multiplicativeDerivative (strand p a f) t := by
  funext x
  simp only [strand, multiplicativeDerivative, mul_add, add_assoc]

theorem window_fits (hL : 10 * N ≤ L) : Fits L (window N) := by
  refine fits_of_small ?_
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  rw [abs_of_nonneg hx₁]
  omega

variable [NeZero L]

theorem placed_eq (hf : Supported N f) (hL : 10 * N ≤ L) :
    placed L f = imageExtension (Int.castAddHom (ZMod L)) (window N) f := by
  rw [← (window_fits hL).restrict_lift]
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : x ∈ (window N).image (Int.castAddHom (ZMod L)) :=
      Finset.mem_image.mpr ⟨x.valMinAbs, hx, x.coe_valMinAbs⟩
    rw [restrictTo, ite_eq_left he]
    rfl
  · simp [placed, restrictTo, hf _ hx]

theorem centered_gap {x y : ZMod L} (hL : 10 * N ≤ L)
    (hx : x.valMinAbs ∈ window N) (hy : y.valMinAbs ∈ window N) :
    (y - x).valMinAbs = y.valMinAbs - x.valMinAbs := by
  apply (ZMod.valMinAbs_spec _ _).mpr
  refine ⟨by rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
  obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
  exact ⟨by omega, by omega⟩

theorem placed_derivative (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t =
      placed L (multiplicativeDerivative f t.valMinAbs) := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have he : (x + t).valMinAbs = x.valMinAbs + t.valMinAbs := by
      apply (ZMod.valMinAbs_spec _ _).mpr
      refine ⟨by rw [Int.cast_add, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs], ?_⟩
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨ht₁, ht₂⟩ := abs_lt.mp ht
      exact ⟨by omega, by omega⟩
    simp only [multiplicativeDerivative, placed, he]
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem placed_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L)
    {t : ZMod L} (ht : ¬ |t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L f) t = fun _ => 0 := by
  funext x
  by_cases hx : x.valMinAbs ∈ window N
  · have ht' : (x + t).valMinAbs ∉ window N := by
      intro hy
      have he := centered_gap hL hx hy
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      exact ht (abs_lt.mpr ⟨by omega, by omega⟩)
    simp [multiplicativeDerivative, placed, hf _ ht']
  · simp [multiplicativeDerivative, placed, hf _ hx]

theorem strand_diff_zero (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p)
    {t : ZMod L} (ht : ¬ |(p : ℤ) * t.valMinAbs| < (N : ℤ)) :
    multiplicativeDerivative (placed L (strand p a f)) t = fun _ => 0 := by
  funext x
  by_cases hx : (a : ℤ) + p * x.valMinAbs ∈ window N
  · have hy : (a : ℤ) + p * (x + t).valMinAbs ∉ window N := by
      intro hy
      have hm (u : ℤ) (hu : (a : ℤ) + p * u ∈ window N) : u ∈ window N := by
        obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hu
        have h := strand_lower ha h₀
        have hp := le_mul_of_one_le_left h (by omega : 1 ≤ (p : ℤ))
        exact Finset.mem_Ico.mpr ⟨h, by omega⟩
      have he := centered_gap hL (hm _ hx) (hm _ hy)
      rw [add_sub_cancel_left] at he
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_Ico.mp hx
      obtain ⟨hy₁, hy₂⟩ := Finset.mem_Ico.mp hy
      apply ht
      rw [he, mul_sub]
      exact abs_lt.mpr ⟨by omega, by omega⟩
    simp [multiplicativeDerivative, placed, strand, hf _ hy]
  · simp [multiplicativeDerivative, placed, strand, hf _ hx]

end Chowla.Witness
