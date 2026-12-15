module

public import Chowla.OrbitReduction.Axis

/-! # Simultaneous reduction of all polynomial coefficients

At each basis index we correct the finite support of the current logarithm.
The support can change after a correction. The triangular identities show
that earlier basis indices stay fixed and that no new monomials appear at
the current index.
-/

@[expose] public section
noncomputable section
open Module Finset OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction.Grid

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

theorem adjust (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (S : Finset (σ →₀ ℕ)) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α ∈ S, |coord b q α j| ≤ B) ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ∉ S) → coord b q β i = coord b p β i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨p,Same.refl Γ p,by simp,fun _ _ _ _ => rfl⟩
  | @insert α S hα ih =>
    obtain ⟨p',hp',ha,hb⟩ := ih
    obtain ⟨q,hq,hqα,hq'⟩ := H.move p' j α
    refine ⟨q,hq.trans hp',?_,?_⟩
    · intro β hβ
      rcases mem_insert.mp hβ with h | h
      · exact h.symm ▸ hqα
      · rw [hq' _ _ le_rfl (.inr (fun he => hα (he ▸ h)))]
        exact ha β h
    · intro β i hi h
      rw [hq' _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inl he))))]
      exact hb _ _ hi (h.imp_right (fun hn he => hn (mem_insert.mpr (.inr he))))

theorem adjust_row (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) (j : Fin d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ (∀ α, |coord b q α j| ≤ B) ∧
      ∀ β i, i < j → coord b q β i = coord b p β i := by
  classical
  obtain ⟨q,hq,hb,hu⟩ := H.adjust p j (coefficients p.log).support
  refine ⟨q,hq,?_,fun β i hi => hu _ _ hi.le (.inl hi.ne)⟩
  intro α
  by_cases ha : α ∈ (coefficients p.log).support
  · exact hb _ ha
  · rw [hu _ _ le_rfl (.inr ha),coord,Finsupp.notMem_support_iff.mp ha]
    simpa only [map_zero,Finsupp.zero_apply,abs_zero] using H.pos.le

theorem adjust_first (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (n : ℕ) (hn : n ≤ d) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧
      ∀ α (j : Fin d), j.val < n → |coord b q α j| ≤ B := by
  induction n with
  | zero => exact ⟨p,Same.refl Γ p,fun _ _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨p',hp',h⟩ := ih (Nat.le_of_succ_le hn)
    let j : Fin d := ⟨n,hn⟩
    obtain ⟨q,hq,hj,he⟩ := H.adjust_row p' j
    refine ⟨q,hq.trans hp',?_⟩
    intro α i hi
    rcases (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)) with hlt | hr
    · rw [he _ _ (show i < j from hlt)]
      exact h α i hlt
    · rw [show i = j from Fin.ext hr]
      exact hj α

theorem reduce (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ ∀ α j, |coord b q α j| ≤ B := by
  obtain ⟨q,hq,h⟩ := H.adjust_first p d le_rfl
  exact ⟨q,hq,fun α j => h α j j.isLt⟩

end Chowla.OrbitReduction.Grid
