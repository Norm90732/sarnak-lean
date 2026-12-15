module

public import Chowla.Prefix.Average
public import Chowla.Prefix.Dictionary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Recovery after removing the prefix

The tolerances and length thresholds are chosen explicitly. The global
fit is needed only at the precision prescribed by the prefix modulus.
The proof takes the ordinary cutoff limit before increasing any parameters.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

/-- Quantitative length and record budget for the fixed common suffix. -/
structure Budget (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  length : ∀ b, A.H b ≤ K
  bins : Fintype.card B ≤ K
  period : Real.log A.M ≤ (K : ℝ)^3
  band : (K : ℝ)^4 ≤ (primes P).card
  words : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card

/-- Prefix and suffix estimates at a single choice of parameters. -/
structure Estimates (u : Cut) (ε : ℝ) (K F : ℕ) (t : ℝ) (f : Obs)
    (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) : Prop where
  mass : A.Mass ε
  budget : A.Budget K D
  fit : Fit u F f (t^2)
  time : ∀ b, 6*A.T b ≤ F
  tol : 0 ≤ t
  precise : (A.M : ℝ) * t ≤ ε
  bound : ∀ b, UnitBound (C b)
  slides : ∀ b, Slides (P * A.H b) (C b) (D b)
  cost : A.cost u f C ≤ ε

include A in
theorem has_bin : Nonempty B := by
  by_contra! h
  have hh := A.q_sum
  simp at hh

variable {u : Cut} {K F : ℕ} {t ε η : ℝ} {f : Obs} {C : B → Obs}
  {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

/-- The ordinary conclusion at one scale. The error constant is `38` and
the logarithmic cost constant is `10`. -/
theorem remove (h : A.Estimates u ε K F t f C D) (hP : 0 < P)
    (hK : 0 < K) (hε : 0 ≤ ε) (he : 38*ε ≤ η) (hn : 10 ≤ η*K) :
    ∃ S : Finset (Fin P → ℝ), UnitBound (A.prediction C) ∧ Slides P (A.prediction C) S ∧
      Real.log S.card ≤ η * (primes P).card ∧
      Fit u 2 f (η^2) ∧ recoveryCost u P f (A.prediction C) ≤ η := by
  obtain ⟨S, hS, hs⟩ := A.slides_budget hP h.budget.length h.slides hK h.budget.bins
    h.budget.period h.budget.band h.budget.words
  have hK' : (0:ℝ) < K := Nat.cast_pos.mpr hK
  have hprime : (primes P).Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    ((pow_pos hK' 4).trans_le h.budget.band))
  refine ⟨S, A.prediction_unit C, hS, ?_, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hK'
    exact hs.trans ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg _)).trans_eq (by ring))
  · obtain ⟨b⟩ := A.has_bin
    have hF := h.time b
    have hT := A.T_pos b
    have hm : (1:ℝ) ≤ A.M := by exact_mod_cast A.hM
    have ht := (le_mul_of_one_le_left h.tol hm).trans h.precise
    exact (h.fit.restrict (show 2 ≤ F by omega)).weaken
      (pow_le_pow_left₀ h.tol (by linarith only [ht, he, hε] : t ≤ η) 2)
  · exact (A.recovery_bound h.mass hε hprime h.fit h.tol h.time h.bound).trans
      (by linarith only [h.cost, h.precise, he])

end Family

/-- Arbitrarily precise prefix estimates with arbitrarily large prefix
and final scales. The finite alphabets can change with each choice. -/
def Supply (u : Cut) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
    ∃ P K : ℕ, N ≤ P ∧ N ≤ K ∧
    ∃ (B : Type) (ι : B → Type) (_ : Fintype B) (_ : ∀ b, Fintype (ι b))
      (A : Family B ι P) (F : ℕ) (t : ℝ) (f : Obs)
      (C : B → Obs) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)),
      A.Estimates u ε K F t f C D

/-- Removing the prefix produces ordinary recovery at every requested
tolerance and above every requested threshold. -/
theorem recovery {u : Cut} (h : Supply u) : Recovery u := by
  intro η hη N
  obtain ⟨k, hk⟩ := exists_nat_gt (10 / η)
  let n := max (N+1) k
  obtain ⟨P, K, hP, hK, B, ι, finB, finι, A, F, t, f, C, D, est⟩ :=
    h (η / 38) (by positivity) n
  have hkK : k ≤ K := (le_max_right _ _).trans hK
  have hn : 10 ≤ η * K := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.le.trans (Nat.cast_le.mpr hkK)
  have hn₀ : N+1 ≤ n := le_max_left _ _
  obtain ⟨S, hC, hD, hsize, hf, herr⟩ :=
    A.remove est (by omega) (by omega) (by positivity) (by linarith) hn
  exact ⟨P, by omega, A.prediction C, S, f, hC, hD, hsize, hf, herr⟩

end Chowla.Prefix
