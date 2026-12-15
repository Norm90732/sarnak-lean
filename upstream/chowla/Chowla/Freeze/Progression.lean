module

public import OAI.Combinatorics.Progressions.Lattices.ComparableResidueProgressionPartition
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

/-! # Retention of complex correlation along a short progression

The residue classes modulo the fixed step are split into comparable
subprogressions. The last fragment is merged in each residue class.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Freeze

variable {N m L : ℕ} {f g : ℕ → ℂ} {δ ε : ℝ}

private theorem sum_partition {α : Type} [AddCommMonoid α]
    (P : FiniteProgressionPartition N) (u : ℕ → α) :
    ∑ j ∈ range N, u j =
      ∑ i : P.Label, ∑ j ∈ range (P.length i), u (P.start i + P.step i * j) := by
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp P.equiv, Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [← Fin.sum_univ_eq_sum_range (fun j => u (P.start i + P.step i * j))]
  simp only [P.equiv_val]

private theorem norm_card (f : ℕ → ℂ) (n : ℕ) :
    ‖∑ i ∈ range n, f i‖ = (n:ℝ) * ‖𝔼 i ∈ range n, f i‖ := by
  rw [← card_mul_expect, norm_mul, card_range, Complex.norm_natCast]

theorem progression (hm : 0 < m) (hL : 0 < L) (hfit : m*L ≤ N)
    (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, L ≤ n ∧ n < 2*L ∧ a + m*(n-1) < N ∧
      δ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖ := by
  obtain ⟨P,hstep,hlen⟩ :=
    FiniteProgressionPartition.exists_comparable_residue_partition N m L hm hL hfit
  have hN := (Nat.mul_pos hm hL).trans_le hfit
  have he : ∑ i : P.Label, (P.length i:ℝ) = N := by
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      (sum_partition P (fun _ => (1:ℝ))).symm
  have : Nonempty P.Label := ⟨(P.equiv.symm ⟨0,hN⟩).1⟩
  by_contra! hno
  have hlt : ‖∑ j ∈ range N, f j‖ < (N:ℝ)*δ := by
    rw [sum_partition P f, ← he,sum_mul]
    refine (norm_sum_le _ _).trans_lt (sum_lt_sum_of_nonempty univ_nonempty (fun i _ => ?_))
    have hpos := hL.trans_le (hlen i).1
    have hpt := P.point_lt i (show P.length i-1 < P.length i by omega)
    rw [hstep i] at hpt ⊢
    rw [norm_card (fun j => f (P.start i + m*j))]
    exact mul_lt_mul_of_pos_left (hno (P.start i) (P.length i) (hlen i).1 (hlen i).2 hpt)
      (Nat.cast_pos.mpr hpos)
  rw [norm_card] at hlt
  exact (not_lt.mpr (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg N))) hlt

theorem retain (hN : 0 < N) (hf : δ ≤ ‖𝔼 j ∈ range N, f j‖)
    (hg : ∀ j < N, ‖f j - g j‖ ≤ ε) :
    δ - ε ≤ ‖𝔼 j ∈ range N, g j‖ := by
  have he : ‖𝔼 j ∈ range N, f j‖ - ‖𝔼 j ∈ range N, g j‖ ≤ ε := by
    refine (norm_sub_norm_le _ _).trans ?_
    rw [← expect_sub_distrib]
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (expect_le ⟨0,mem_range.mpr hN⟩ (fun i hi => hg _ (mem_range.mp hi)))
  linarith only [hf, he]

end Chowla.Freeze
