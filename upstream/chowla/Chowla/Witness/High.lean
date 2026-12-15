module

public import Chowla.Witness.Long
public import Chowla.Witness.Short
public import Chowla.Minimax.High

/-! # High-order detection for the minimax argument -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

variable {P H s : ℕ}

theorem joinOrder_ge_two (hs : 2 ≤ s) : 2 ≤ joinOrder s := by
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) hs
  unfold joinOrder
  omega

/-- Long progression branch with the pairing threshold of minimax. -/
theorem long_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ P → 2^(C*(u+1))*P ≤ H →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s H δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder s) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_long hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hp hh hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hp hh hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

/-- First-scale branch with the pairing threshold of minimax. -/
theorem short_high (hs : 0 < s) :
    ∃ C : ℕ, 0 < C ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {D δ τ η : ℝ}
      {S : Finset ℕ} {w : S → ℝ},
      2^(C*(u+1)) ≤ H → 2^(C*(u+1)^2)*H ≤ P →
      S ⊆ primes P → 0 < D → (∀ p, 0 ≤ w p) →
      (∀ p, ((primes P).card:ℝ) * w p ≤ D) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ →
      Extract.Direct W s (shortLength (orderOffset s) u) δ τ → 4*D*δ ≤ η^2 / 4 →
      High W S (P*H) w (joinOrder (2^s)) η ((2⁻¹:ℝ)^(C*(u+1))) := by
  obtain ⟨C,hC,h⟩ := high_short hs
  refine ⟨C,hC,?_⟩
  intro u P H W D δ τ η S w hh hp hS hD hw hcap hδ hτ hcost hd he v hv B hB hc
  exact h hh hp hS hD hw hcap hB hδ hτ hcost hd hv (he.trans hc)

end Chowla.Witness
