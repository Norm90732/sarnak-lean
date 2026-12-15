module

public import Chowla.PeriodicTwists.Classes
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Ring

/-! # Uniform bounds for a fixed reduced residue

Multiply by the number of characters before taking absolute values.
After summing over all blocks, orthogonality costs no factor of the
modulus or of the number of characters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {m r : ℕ} [NeZero m] {f : ℕ → ℂ} {R : ℝ}

theorem character_expansion (D : Finset ℕ) (hr : Nat.Coprime r m) (f : ℕ → ℂ) :
    (m.totient:ℂ) * residueSum D m r f =
      ∑ χ : DirichletCharacter ℂ m, χ (r:ZMod m)⁻¹ * ∑ n ∈ D, f n * χ n := by
  have hu := (ZMod.isUnit_iff_coprime r m).mpr hr
  unfold residueSum
  simp only [mul_sum]
  rw [sum_comm (t := D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (if (r:ZMod m) = (n:ZMod m) then (m.totient:ℂ) else 0) * f n := by
      simp only [ZMod.natCast_eq_natCast_iff]
      split <;> simp
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, sum_mul]
      exact sum_congr rfl fun χ _ => by ring

theorem residue_norm_sum_le (hr : Nat.Coprime r m)
    (hχ : ∀ χ : DirichletCharacter ℂ m,
      ∑ i ∈ A, ‖∑ n ∈ B i, f n * χ n‖ ≤ R) :
    ∑ i ∈ A, ‖residueSum (B i) m r f‖ ≤ R := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ A, ∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ B i, f n * χ n‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Complex.norm_natCast, ← norm_mul, character_expansion _ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ _χ : DirichletCharacter ℂ m, R := by
      rw [sum_comm]
      exact sum_le_sum fun χ _ => hχ χ
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul]

end Chowla.PeriodicTwists
