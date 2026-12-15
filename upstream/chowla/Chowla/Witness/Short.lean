module

public import Chowla.Witness.Budget
public import Chowla.Extract.Dyadic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Full-interval detection by transposing prime steps

For the first scale the original prime can exceed the local word length.
Use the short-grid estimate first and concatenate along its auxiliary primes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

private theorem short_scale (A B d : ℕ) :
    ∃ C : ℕ, 0 < C ∧ B ≤ C ∧ ∀ u : ℕ,
      let v := A*(B*(u+1)+1)
      v ≤ C*(u+1) ∧ 2^(2*v) * (4*shortLength d u) ≤ 2^(C*(u+1)) := by
  let C := 2*(A*(B+1))+B+d+4
  refine ⟨C, by unfold C; omega, by unfold C; omega, ?_⟩
  intro u v
  have h : 2*v + (2 + (u+d)) ≤ C*(u+1) := by
    unfold v C
    nlinarith
  refine ⟨by omega, ?_⟩
  rw [shortLength, show 4 = (2:ℕ)^2 by decide, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

private theorem short_cover {b J : ℕ} (hJ : J ≤ H)
    (hP : 2^b * H ≤ P) : 2^b * J^2 ≤ P*H := by
  rw [sq, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_left _ hJ).trans hP) hJ

/-- Short rows. The auxiliary grid has a prescribed length depending only
    on the detection order and signal precision. -/
theorem high_short (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      let K := shortLength (orderOffset s) u
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s K δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder (2^s))
        (window (P*H)) (padWord B) := by
  obtain ⟨A, _, hjoin⟩ := join_dyadic (show 0 < (2:ℕ)^s by positivity)
  obtain ⟨B, _, h⟩ := high_dyadic hs
  obtain ⟨C,hC,hBC,hsz⟩ := short_scale A B (orderOffset s)
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ S w f v K hH hP hS hD hw hcap hf hδ hτ hcost hd hv hc
  let J := auxStep H K
  let b := A * (B*(u+1)+1)
  obtain ⟨hb,hj⟩ := hsz u
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hP' : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hh : 2^(B*(u+1)) ≤ H :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans hH
  have hp : 2^(B*(u+1)^2) ≤ P :=
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hBC)).trans
      ((Nat.le_mul_of_pos_right _ hH').trans hP)
  have hrow := h hh hp hS hD hw hcap hf hδ hτ hcost hd hv hc
  have hK : 0 < K := by unfold K shortLength; positivity
  have hJ : 2^(2*b) ≤ J := (Nat.le_div_iff_mul_le (by positivity : 0 < 4*K)).mpr (hj.trans hH)
  have hj' : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have h₀ : b ≤ C*(u+1)^2 := hb.trans (Nat.mul_le_mul_left C
    (by rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega)))
  have hN : 2^b * J^2 ≤ P*H :=
    short_cover (Nat.div_le_self _ _) ((Nat.mul_le_mul_right H
      (Nat.pow_le_pow_right (by decide) h₀)).trans hP)
  have hn : J ≤ P*H :=
    (Nat.div_le_self H (4*K)).trans (Nat.le_mul_of_pos_left _ hP')
  have heq : padded (P*H) J = rowLength (P*H) J 0 := by simp [padded, rowLength]
  obtain ⟨hM,hMN,hcover⟩ := rowLength_spec hj' hn (by omega : 0 < J)
  rw [← heq] at hM hMN hcover
  rw [zero_add] at hcover
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hb).trans ?_
  exact hjoin hJ hN (padWord_supported f) (padWord_bound hf) hM hMN hcover hrow.le

end Chowla.Witness
