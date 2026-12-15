module

public import Chowla.Minimax.Approximation
public import Chowla.Minimax.High
public import Chowla.Extract.Weighted
public import Chowla.Sieve.Selection

/-! # Finite high-order and inverse-theorem interfaces for Part D

The shorter prime band S is a subset of the full dyadic band. The only
size condition here is H ≥ 2. In particular no special factorization
of H is needed in the small-prime application.
-/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3

namespace Chowla.Minimax
open Levels Entropy Entropy.Row Raise Reverse Extract Law

variable {P H k : ℕ} {S : Finset ℕ} {D η ρ τ : ℝ}
  {W : IntegerWaves} {Good : (ℤ → ℂ) → Prop}

theorem band (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hwit : Witness W.toWaves S (P*H) (reciprocal S) (tests (P*H) Good) η τ)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η := by
  refine calibrated hS hsub (fun p hp => (mem_primes.mp (hsub hp)).2) ?_ W.relative
    (band_weight_cap hsub hD hcount) hD hτ (tests_bound hG) hwit hlift
  intro p hp
  exact (mem_primes.mp (hsub hp)).1.2.le.trans
    ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_left _ hH))

theorem High.approximation (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : ∀ f : ℤ → ℂ, (∀ x ∈ window (P*H), ‖f x‖ ≤ 1) →
      ρ ≤ finiteSupportGowersNorm k (window (P*H)) f →
        ∃ U, Good U ∧ τ ≤ ‖finiteCorrelation (window (P*H)) f U‖)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  band hS hsub hH hD hcount hτ hG (h.witness hinv) hlift

theorem High.approximation_of_inverseOn (h : High W S (P*H) (reciprocal S) k η ρ)
    (hS : S.Nonempty) (hsub : S ⊆ primes P) (hH : 2 ≤ H)
    (hD : 0 < D) (hcount : 2 * ((primes P).card:ℝ) ≤ D * S.card)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hG : ∀ U, Good U → ∀ i, ‖U i‖ ≤ 1)
    (hinv : Sieve.InverseOn k (P*H) (ρ/2) τ Good)
    (hlift : LiftPairing W.toWaves (primes P) (P*H) (tests (P*H) Good)
      (sparseSize τ) (τ/20) (τ/(40*D))) :
    Approximation W.toWaves S (P*H) η :=
  h.approximation hS hsub hH hD hcount hτ hG
    (fun f hf hg => hinv f hf ((half_lt_self hρ).trans_le hg)) hlift

end Chowla.Minimax
