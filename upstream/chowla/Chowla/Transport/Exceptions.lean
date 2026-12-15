module

public import Chowla.Transport.Vector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Uniform prime tests at all positive degrees and multipliers -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {P T U J M : ℕ} {Q H : ℝ}

theorem tests_outside (v : ι → ℝ) (hd : ∀ i, d i ≤ J)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T U)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hu : U*Q ≤ H) :
    ∃ E ⊆ primes P, T*E.card ≤ Fintype.card ι * M * (primes P).card ∧
      ∀ p ∈ primes P, p ∉ E → Tests d P U p M Q H v := by
  let I := (univ.filter fun i => 0 < d i) ×ˢ Icc 1 M
  let j (x : ι × ℕ) := d x.1
  let α (x : ι × ℕ) := x.2 * v x.1
  have hj (x) (hx : x ∈ I) : 0 < j x ∧ j x ≤ J :=
    ⟨(mem_filter.mp (mem_product.mp hx).1).2, hd x.1⟩
  obtain ⟨E, hE, hc, h⟩ := recurrence_dilated I j α hrec hj hH hQ hu
  refine ⟨E, hE, hc.trans (Nat.mul_le_mul_right _ ?_), ?_⟩
  · unfold I
    rw [card_product, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.mul_le_mul_right _ (card_le_univ _)
  intro p hp he i hi m hm hm'
  exact h p hp he (i,m) (mem_product.mpr
    ⟨mem_filter.mpr ⟨mem_univ _,hi⟩, mem_Icc.mpr ⟨hm,hm'⟩⟩)

end Chowla.Transport
