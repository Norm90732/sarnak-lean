module

public import Chowla.Witness.Join

/-! # Concatenation on the exact progression intervals -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse

namespace Chowla.Witness

variable {N P s p a i : ℕ} {f : ℤ → ℂ} {S : Finset ℕ} {m : ℕ → ℕ → ℕ}

/-- Exact number of terms in the progression a + p i < N. -/
def rowLength (N p a : ℕ) : ℕ := (N - a + p - 1) / p

theorem lt_rowLength (hp : 0 < p) : i < rowLength N p a ↔ a + p * i < N := by
  rw [rowLength, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hp, Nat.succ_mul,
    Nat.mul_comm i p]
  omega

theorem rowLength_eq_card (hp : 0 < p) (N a : ℕ) :
    rowLength N p a = ((Finset.range N).filter fun i => a + p * i < N).card := by
  have he : (Finset.range N).filter (fun i => a + p * i < N) =
      Finset.range (rowLength N p a) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, lt_rowLength hp]
    have h := Nat.le_mul_of_pos_left i hp
    omega
  rw [he, Finset.card_range]

theorem rowLength_spec (hp : 0 < p) (hpn : p ≤ N) (ha : a < p) :
    0 < rowLength N p a ∧ rowLength N p a ≤ N ∧ N ≤ a + p * rowLength N p a := by
  constructor
  · exact (lt_rowLength hp).mpr (by simp; omega)
  constructor
  · exact le_of_not_gt fun h => by
      have := (lt_rowLength hp).mp h
      have := Nat.le_mul_of_pos_left N hp
      omega
  · exact le_of_not_gt fun h => (lt_irrefl _) ((lt_rowLength hp).mpr h)

theorem strand_mem (hp : 0 < p) {x : ℤ} (hx : x ∈ window (rowLength N p a)) :
    (a : ℤ) + p * x ∈ window N := by
  obtain ⟨h₀,h₁⟩ := Finset.mem_Ico.mp hx
  have h : x.toNat < rowLength N p a := by omega
  have h' : (a : ℤ) + p * (x.toNat : ℤ) < N := by exact_mod_cast (lt_rowLength hp).mp h
  rw [Int.toNat_of_nonneg h₀] at h'
  exact Finset.mem_Ico.mpr ⟨by positivity, h'⟩

/-- The exact-length progression inequality. Only the values on the
    integer interval are constrained. -/
theorem join_exact (hs : 0 < s) (hP : 0 < P) (hN : 4 * P ≤ N)
    (hS : S.Nonempty) (hband : ∀ p ∈ S, P ≤ p ∧ p < 2 * P)
    (hc : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p.Coprime q)
    (hu : ∀ x ∈ window N, ‖f x‖ ≤ 1) :
    rowEnergy s (rowLength N) S f ^ joinPower s ≤ joinLoss s *
      (finiteSupportGowersNorm (joinOrder s) (window N) f ^ (2 ^ joinOrder s) +
        cost s * (32 * (P : ℝ)^2 / N + 1 / S.card)) := by
  let g : ℤ → ℂ := fun x => if x ∈ window N then f x else 0
  have hg : ∀ x ∈ window N, f x = g x := fun x hx => (ite_eq_left hx).symm
  have hgu : ∀ x, ‖g x‖ ≤ 1 := by
    intro x
    by_cases hx : x ∈ window N
    · rw [← hg x hx]
      exact hu x hx
    · simp only [g, ite_eq_right hx, norm_zero, zero_le_one]
  have hgs : Supported N g := fun _ hx => ite_eq_right hx
  have hr : rowEnergy s (rowLength N) S f = rowEnergy s (rowLength N) S g := by
    apply Finset.expect_congr rfl
    intro p hp
    apply Finset.expect_congr rfl
    intro a _
    have he : rowNorm s (rowLength N p a) f p a = rowNorm s (rowLength N p a) g p a := by
      apply finiteSupportGowersNorm_congr_on
      intro x hx
      exact hg _ (strand_mem (hP.trans_le (hband p hp).1) hx)
    rw [he]
  rw [hr, finiteSupportGowersNorm_congr_on _ _ _ _ hg]
  refine join hs hP hN hS hband hc hgs hgu ?_
  intro p hp a ha
  obtain ⟨h₀,h₁⟩ := hband p hp
  exact rowLength_spec (hP.trans_le h₀) (by omega) ha

end Chowla.Witness
