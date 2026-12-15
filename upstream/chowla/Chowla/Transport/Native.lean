module

public import Chowla.Transport.NativeOperations
public import Chowla.Transport.Envelope

/-! # Uniform progression transport in the original nilmanifold basis -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport
open Chowla.Sieve

lemma native_envelope_bound (s C : ℕ) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p : ℝ, 0 ≤ p → ∀ d D : ℕ, (d:ℝ) ≤ p → (D:ℝ) ≤ Real.exp p →
      envelope s C C d (nativeHeight p) D ≤ cap B p := by
  obtain ⟨K,_,h⟩ := envelope_bound s C C
  let R : Polynomial ℕ :=
    ((Polynomial.X + Polynomial.C 3)^11 + 1 + Polynomial.C K)^K
  obtain ⟨B,hB,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨B,hB,?_⟩
  intro p hp d D hd hb
  have hq : 1 ≤ p+3 := by linarith
  have hl : p ≤ (p+3)^11+1 :=
    (show p ≤ p+3 by linarith).trans ((le_self_pow₀ hq (by decide)).trans
      (le_add_of_nonneg_right zero_le_one))
  have he := h _ (hp.trans hl) d _ D (hd.trans hl) (nativeHeight_le hp)
    (hb.trans (Real.exp_le_exp.mpr hl))
  have hR' := hR p hp
  simp only [R, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom, Nat.cast_ofNat] at hR'
  exact Nat.cast_le.mp (he.trans ((Real.exp_le_exp.mpr hR').trans (Nat.le_ceil _)))

/-- The input has no requirement that its rational basis be adapted.
The target subspaces may be images of filtration layers in another
nilmanifold of the same complexity, via native_image_spanned. -/
theorem native_factor_uniform {s : ℕ} (hs : 1 ≤ s) :
    ∃ B w : ℕ, 2 ≤ B ∧ 0 < w ∧ ∀ᶠ T : ℕ in atTop,
      ∀ (u : ℝ), 0 ≤ u → ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      ∀ (P : ℕ) (N : ℝ), 2^((T*cap B u)^w) ≤ P → 1 ≤ N →
        ((2:ℝ)^s+1)*((T*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < N →
        Controlled (progression D.filtration.realification) A.real.group
          (Quality D.filtration D.basis N X)
          (Quality D.filtration D.basis (P*N) (cap B u))
          (Quality D.filtration D.basis N (cap B u)) P T 1 (cap B u) := by
  obtain ⟨C,hC⟩ := native_operations_exist s
  obtain ⟨B,hB,he⟩ := native_envelope_bound s C
  obtain ⟨w,hw,hrec⟩ := prime_recurrence_uniform s
  obtain ⟨T₀,h₀⟩ := eventually_atTop.mp hrec
  refine ⟨B,w,hB,hw,?_⟩
  filter_upwards [eventually_ge_atTop T₀] with T hT
  intro u hu L _ _ d D A hD X hX hA P N hp hN hsml
  have hH : 1 ≤ nativeHeight u := one_le_ceil_exp _
  have hF (j : ℕ) := (native_spanned D hD j).mono (nativeHeight_ge hu).1
  have hA' (j : ℕ) := (hA j).mono (nativeHeight_ge hu).2
  have h : Operations D.filtration D.basis (productCap C C (Fintype.card (Fin d)) (nativeHeight u)) := by
    simpa only [Fintype.card_fin] using hC D u hD
  have hen : envelope s C C (Fintype.card (Fin d)) (nativeHeight u) X ≤ cap B u := by
    simpa only [Fintype.card_fin] using he u hu d X hD.1 hX
  have hr := h₀ _ (hT.trans (Nat.le_mul_of_pos_right _ (cap_pos B u))) P hp
  exact A.factor_of_operations hs hH hF hA' h hr (cap_pos B u) hen hN
    (Nat.lt_two_pow_self.trans_le hp) (by rwa [Nat.cast_pow])

end Chowla.Transport
