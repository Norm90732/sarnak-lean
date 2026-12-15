module

public import Chowla.Sieve.CRT
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Boundary cost for a bounded translation

Each coordinate of a cube is uniform. Moving it forward by at most
D can cross either endpoint of the support or the cyclic wrap point
only within D residues of that point. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {N : ℕ} [NeZero N] {ι G : Type*} [AddCommGroup G] [Fintype G]

def crossing (u D z : ℕ) : ℝ := if z ∈ Ico (u-D) u then 1 else 0

lemma crossing_nonneg (u D z : ℕ) : 0 ≤ crossing u D z := by
  unfold crossing
  split <;> simp

lemma crossing_bound (u D : ℕ) :
    (𝔼 z : ZMod N, crossing u D z.val) ≤ (D : ℝ) / N := by
  let R := univ.filter fun z : ZMod N => z.val ∈ Ico (u-D) u
  have h : R.card ≤ D := by
    calc
      _ = (R.image ZMod.val).card := (card_image_of_injective _ (ZMod.val_injective N)).symm
      _ ≤ (Ico (u-D) u).card := by
        apply card_le_card
        intro z hz
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
        exact (mem_filter.mp ha).2
      _ ≤ D := by rw [Nat.card_Ico]; omega
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  unfold crossing
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

def boundary (N A B D z : ℕ) : ℝ :=
  crossing N D z + crossing A D z + crossing B D z

lemma boundary_nonneg (A B D N z : ℕ) : 0 ≤ boundary N A B D z :=
  add_nonneg (add_nonneg (crossing_nonneg _ _ _) (crossing_nonneg _ _ _))
    (crossing_nonneg _ _ _)

lemma boundary_bound (A B D : ℕ) (L : G →+ ZMod N) (hs : Function.Surjective L) :
    (𝔼 x, boundary N A B D (L x).val) ≤ 3 * ((D : ℝ) / N) := by
  rw [expect_hom L hs (fun z => boundary N A B D z.val)]
  simp only [boundary, expect_add_distrib]
  linarith [crossing_bound (N := N) N D, crossing_bound (N := N) A D,
    crossing_bound (N := N) B D]

lemma safe_add {D A B a : ℕ} (z : ZMod N) (ha : a ≤ D)
    (hs : boundary N A B D z.val < 1) :
    (z + a).val = z.val + a ∧
      ((z + a).val ∈ Ico A B ↔ z.val ∈ Ico A B) := by
  have hs' : z.val ∉ Ico (N-D) N ∧ z.val ∉ Ico (A-D) A ∧ z.val ∉ Ico (B-D) B := by
    unfold boundary crossing at hs
    split_ifs at hs <;> first | linarith | tauto
  simp only [mem_Ico] at hs' ⊢
  have hN := z.val_lt
  have han : a < N := by omega
  have hl : z.val + (a : ZMod N).val < N := by rw [ZMod.val_natCast_of_lt han]; omega
  rw [ZMod.val_add_of_lt hl, ZMod.val_natCast_of_lt han]
  omega

def window (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) : ℝ :=
  if ∀ i ∈ U, (L i x).val ∈ Ico A B then 1 else 0

omit [Fintype G] [NeZero N] in
lemma abs_window_le (U : Finset ι) (A B : ℕ) (L : ι → G →+ ZMod N) (x : G) :
    |window U A B L x| ≤ 1 := by
  unfold window
  split <;> simp

end Chowla.Sieve
