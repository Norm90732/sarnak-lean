module

public import Chowla.Witness.Budget
public import Chowla.Extract.Weighted
public import Chowla.Direct.Waves
import Mathlib.Tactic.Ring

/-! # Full-interval detection from the long prime rows

The prime law may be any nonnegative weights on a subset of the dyadic
band. Only an upper bound on their density relative to the whole band
is required.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Entropy.Row

variable {P H s : ℕ}

theorem long_rows {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
    {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ}
    (hs : 0 < s) (hP : 200^4 ≤ P) (hH : 0 < H)
    (hS : S ⊆ primes P) (hD : 0 < D) (hw : ∀ p, 0 ≤ w p)
    (hcap : ∀ p, ((primes P).card:ℝ) * w p ≤ D) (hB : ∀ i, ‖B i‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Extract.Direct W s H δ τ)
    (hv : LocalRows W.toWaves S (P*H) 1 v)
    (hc : 4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖) :
    τ^(2^s) * δ ≤ rows s H (primes P) (padWord B) := by
  have hv' := dilute_localRows hD hw hcap hv
  have hp : 0 < P := by omega
  refine Chowla.Direct.rows_of_hasRows (hasRows_of_localRows hv') hs hp hH rfl
    (band_nonempty hP) (fun _ h => (mem_primes.mp h).1) (padWord_supported B)
    (padWord_bound hB) hδ hτ hd ?_
  apply (mul_le_mul_iff_right₀ hD).mp
  rw [dilute_pair hD hS (band_nonempty hP), show D * (4 * δ) = 4 * D * δ by ring]
  exact hc

/-- Long rows, at order s before concatenation. All scale constants
    are chosen independently of the signal precision u. -/
theorem high_long (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ : ℝ} {S : Finset ℕ}
      {w : S → ℝ} {B : Fin (P*H) → ℂ} {v : ∀ _p : S, Fin (P*H) → ℂ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) → (∀ i, ‖B i‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Extract.Direct W s H δ τ →
      LocalRows W.toWaves S (P*H) 1 v →
      4*D*δ ≤ ‖pair B (fun n => cav w (fun p => v p n))‖ →
      (2⁻¹:ℝ)^(C*(u+1)) ≤ finiteSupportGowersNorm (joinOrder s)
        (window (P*H)) (padWord B) := by
  obtain ⟨A,hA,hjoin⟩ := join_dyadic hs
  refine ⟨2*A,by omega,?_⟩
  intro u P H W D δ τ S w B v hp hh hS hD hw hcap hB hδ hτ hcost hd hv hc
  have hb : 34 ≤ A*(u+1) := hA.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hp' : 200^4 ≤ P := (show 200^4 ≤ (2:ℕ)^34 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_assoc]; omega : 34 ≤ 2*A*(u+1))).trans hp)
  have hP : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hh
  have hrow := long_rows hs hp' hH hS hD hw hcap hB hδ hτ hd hv hc
  have hu : A * (u+1) ≤ 2*A*(u+1) := by rw [Nat.mul_assoc]; omega
  have hn : (2:ℕ)^(A*(u+1))*P^2 ≤ P*H := by
    rw [show 2^(A*(u+1))*P^2 = P * (2^(A*(u+1))*P) by ring]
    exact Nat.mul_le_mul_left P ((Nat.mul_le_mul_right P
      (Nat.pow_le_pow_right (by decide) hu)).trans hh)
  rw [Nat.mul_assoc] at hp
  refine (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hu).trans ?_
  exact hjoin hp hn (padWord_supported B) (padWord_bound hB) hH
    (Nat.le_mul_of_pos_left H hP) le_rfl (hcost.trans hrow)

end Chowla.Witness
