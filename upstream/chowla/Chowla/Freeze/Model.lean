module

public import Chowla.Freeze.Comap
public import OAI.Combinatorics.Progressions.Nilpotent.ChosenBCHGrids
public import OAI.Combinatorics.Progressions.Estimates.RationalPowerHeight
public import OAI.Combinatorics.Progressions.Polynomial.AdaptedPolynomialSubstitution
import Mathlib.Tactic.Linarith

/-! # Controlled native geometry on any rational Lie subalgebra

Only the generators need bounded heights. Their number can be arbitrary.
The resulting model has the induced filtration and the full inverse image
of the ambient lattice. Its basis has bounded height in the original basis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Freeze

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

theorem restricted_model (D : RationalFilteredNilmanifold L s d)
    (K : LieSubalgebra ℚ L) (v : ι → L)
    (hspan : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    {p : ℝ} (hp : 0 ≤ p) (hD : D.GeometryComplexityLE p)
    (hv : ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ p) :
    ∃ E : RationalFilteredNilmanifold K s (finrank ℚ K),
      E.filtration = D.filtration.restrictLieSubalgebra K ∧
      E.lattice = D.lattice.comap (NilpotentLieBCHGroup.map
        (hnil := (D.filtration.restrictLieSubalgebra K).lowerCentralSeries_eq_bot)
        K.incl) ∧
      E.GeometryComplexityLE ((p+3)^11) ∧
      ∀ i k, rationalLogHeight (D.basis.repr (E.basis i : L) k) ≤ p+1 := by
  classical
  let u : ι → K := fun i => ⟨v i, show v i ∈ K.toSubmodule by
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)⟩
  have hu : Submodule.span ℚ (Set.range u) = ⊤ := by
    apply Submodule.map_injective_of_injective K.toSubmodule.subtype_injective
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype,← Set.range_comp]
    exact hspan
  let H := ⌈Real.exp p⌉₊
  have hH : 1 ≤ H := one_le_ceil_exp p
  have hHp : (H:ℝ) ≤ Real.exp (p+1) := ceil_exp_le_exp_add_one hp
  have hpp : p ≤ p+1 := le_add_of_nonneg_right zero_le_one
  have hp1 := hp.trans hpp
  have hd : (Fintype.card (Fin d):ℝ) ≤ p+1 := by
    simpa only [Fintype.card_fin] using hD.1.trans hpp
  obtain ⟨b,N,hN,hNg,hb,hc,hin,hout⟩ :=
    exists_subalgebra_basis_and_grid D.basis K u hu D.lattice hH D.grid_pos
      (fun i k => rationalHeightLE_ceil_exp (hv i k))
      (fun i j k => rationalHeightLE_ceil_exp (hD.2.2.1 i j k))
      D.inner_grid D.outer_grid hp1 hd hHp (hD.2.1.trans (Real.exp_le_exp.mpr hpp))
  let F := D.filtration.restrictLieSubalgebra K
  have hlayer (i : Fin (s+1)) :
      ∃ c : Basis (Fin (finrank ℚ (F.layer (i.val+1)))) ℚ (F.layer (i.val+1)),
        ∀ j k, rationalLogHeight (b.repr (c j : K) k) ≤ (p+1+2)^7 := by
    obtain ⟨c,hh⟩ := exists_comap_basis K.incl.toLinearMap (D.filtration.layer (i.val+1))
      b D.basis (D.layerBasis i) hH (fun k j => hb j k)
      (fun k j => rationalHeightLE_ceil_exp (hD.2.2.2 i j k)) hp1 hd hHp
    exact ⟨c, fun j k => (rationalLogHeight_le_iff _ _).mpr (hh j k)⟩
  choose c hc' using hlayer
  let E : RationalFilteredNilmanifold K s (finrank ℚ K) :=
    { filtration := F
      basis := b
      layerBasis := c
      lattice := D.lattice.comap
        (NilpotentLieBCHGroup.map (hnil := F.lowerCentralSeries_eq_bot) K.incl)
      grid := N
      grid_pos := hN
      inner_grid := hin
      outer_grid := hout }
  have h3 : 1 ≤ p+1+2 := by linarith
  have hbound : p+1 ≤ (p+1+2)^11 :=
    le_trans (by linarith : p+1 ≤ p+1+2) (le_self_pow₀ h3 (by decide))
  have h9 : (p+1+2)^9 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  have h7 : (p+1+2)^7 ≤ (p+1+2)^11 := pow_le_pow_right₀ h3 (by decide)
  rw [show p+3 = p+1+2 by linarith]
  exact ⟨E,rfl,rfl,
    ⟨(Nat.cast_le.mpr (lie_subalgebra_finrank_le D.basis K)).trans (hd.trans hbound),
      hNg.trans (Real.exp_le_exp.mpr h9),
      fun i j k => (rationalLogHeight_le_iff _ _).mpr (hc i j k),
      fun i j k => (hc' i j k).trans h7⟩,
    fun i k => rationalLogHeight_le_of_height (hb i k) hHp⟩

end Chowla.Freeze
