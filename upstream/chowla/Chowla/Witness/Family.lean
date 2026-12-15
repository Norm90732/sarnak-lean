module

public import Chowla.Witness.Scale

/-! # Quantitative Gowers detection at all prime-row stages

Only the local direct implication at the chosen precision is required.
The global Gowers order is 2^s − 1 at positive stages, and 2^(2^s) − 1
at stage zero. Both the scale requirement and the inverse detection
threshold are bounded by one exponential of a fixed polynomial.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s c : ℕ}

/-- Quantitative full-interval detection in exponential parameters. -/
theorem high_family (hs : 0 < s) (hc : 2 ≤ c) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {p : ℝ} {P H H₀ j : ℕ} {W : IntegerWaves} {D η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      0 ≤ p → H = H₀ * P^j → exp ((p+C)^C) ≤ H₀ → H₀^2 ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      (∀ M, 0 < M → Extract.Direct W s M (exp (-p)) (exp (-((p+c)^c)))) →
      4*D*exp (-p) ≤ η^2 / 4 →
      High W S (P*H) w (stageOrder s j) η (exp (-((p+C)^C))) := by
  obtain ⟨A,_,hstage⟩ := high_stages hs
  obtain ⟨C,hC,hb⟩ := precision_bound s A hc
  refine ⟨C,hC,?_⟩
  intro p P H H₀ j W D η S w hp hh hh₀ hP hS hD hw hcap hd he
  obtain ⟨u,hu,hb'⟩ := hb p hp
  have h₀ := dyadic_le_length hb' hh₀
  have hb₁ : A*(u+1) ≤ A*(u+1)^2 := Nat.mul_le_mul_left _ (by
    rw [sq]; exact Nat.le_mul_of_pos_right _ (by omega))
  exact weaker (hstage hh h₀ hP hS hD hw hcap (exp_pos _).le (exp_pos _) hu hd he)
    (exp_neg_le_dyadic ((Nat.cast_le.mpr hb₁).trans hb'))

end Chowla.Witness
