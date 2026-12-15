module

public import Chowla.Transport.Products
public import Chowla.Transport.Costs
public import Chowla.Transport.CoefficientMaps
public import Chowla.Transport.Images

/-! # Multiplication in a rational basis not adapted to the layers -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

lemma Cost.mapCap {f : Data → ℕ} (h : Cost f) (s : ℕ) :
    Cost (fun u => Transport.mapCap s u.d u.d u.H (f u)) := by
  unfold Transport.mapCap
  simp only [pow_mul]
  exact ((dim.mul height).mul h).sup (((height.pow (s+1)).dim_pow.dim_pow).mul h)

lemma product_rebased (s C K : ℕ) :
    ∃ B, ∀ d H D, mapCap s d d H (productCap C K d H (mapCap s d d H D)) ≤
      productCap B B d H D := by
  obtain ⟨B,_,h⟩ := (((Cost.input.mapCap s).product C K).mapCap s).bound
  refine ⟨B,?_⟩
  intro d H D
  obtain ⟨hp,hd,hh,_,hb⟩ := parameter_bounds d H D
  have he := h ⟨d,H,D,parameter d H D,zero_le_one.trans hp,hd,hh,hb⟩
  exact (Nat.cast_le.mp (he.trans (Nat.le_ceil _))).trans
    ((le_max_left _ _).trans (le_max_right _ _))

def nativeHeight (p : ℝ) := ⌈Real.exp ((p+3)^11)⌉₊

lemma nativeHeight_le {p : ℝ} (hp : 0 ≤ p) :
    (nativeHeight p : ℝ) ≤ Real.exp ((p+3)^11 + 1) :=
  ceil_exp_le_exp_add_one (pow_nonneg (by linarith) _)

lemma nativeHeight_ge {p : ℝ} (hp : 0 ≤ p) :
    ⌈Real.exp p⌉₊ ≤ nativeHeight p ∧ ⌈Real.exp ((p+2)^4)⌉₊ ≤ nativeHeight p := by
  have hq : 1 ≤ p+3 := by linarith
  refine ⟨Nat.ceil_mono (Real.exp_le_exp.mpr ?_),Nat.ceil_mono (Real.exp_le_exp.mpr ?_)⟩
  · exact (show p ≤ p+3 by linarith).trans (le_self_pow₀ hq (by decide))
  · exact (pow_le_pow_left₀ (by linarith : 0 ≤ p+2) (by linarith : p+2 ≤ p+3) 4).trans
      (pow_le_pow_right₀ hq (by decide))

theorem native_operations_exist (s : ℕ) :
    ∃ B : ℕ, ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (p : ℝ),
      D.GeometryComplexityLE p →
      Operations D.filtration D.basis (productCap B B d (nativeHeight p)) := by
  obtain ⟨C,K,ho⟩ := operations_exist s
  obtain ⟨B,hB⟩ := product_rebased s C K
  refine ⟨B,?_⟩
  intro L _ _ d D p hD
  have hp := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hq : 1 ≤ p+3 := by linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ p := by simpa using hD.1
  obtain ⟨b,w,_,_,_,hf,hb,hi,hbr⟩ :=
    D.filtration.exists_bounded_sorted_adapted_basis_logHeight D.basis
      (fun i => D.layerBasis i) (fun i => (D.layerBasis i).span_eq)
      hp hd hD.2.2.2 hD.2.2.1
  have hH : 1 ≤ nativeHeight p := one_le_ceil_exp _
  have hbe (i j) : RationalHeightLE (D.basis.repr (b i) j) (nativeHeight p) :=
    rationalHeightLE_ceil_exp ((hb i j).trans ((show p+1 ≤ p+3 by linarith).trans
      (le_self_pow₀ hq (by decide))))
  have hei (i j) : RationalHeightLE (b.repr (D.basis i) j) (nativeHeight p) :=
    rationalHeightLE_ceil_exp ((hi i j).trans (pow_le_pow_right₀ hq (by decide)))
  have hcard : Fintype.card (Fin (finrank ℚ L)) = d := by
    simp only [Fintype.card_fin, finrank_eq_card_basis D.basis]
  have h' := ho D.filtration b w hf _ hH
    (fun i j k => rationalHeightLE_ceil_exp (hbr i j k))
  rw [hcard] at h'
  refine ⟨fun X => le_max_left _ _, ?_, ?_⟩
  · intro N X a r x y hN ha hx
    have ha' := ha.rebase hN.le b hei
    have hx' := hx.rebase hN.le b hei
    rw [hcard, Fintype.card_fin] at ha' hx'
    have hxy := (h'.prod hN ha' hx').rebase hN.le D.basis hbe
    rw [hcard, Fintype.card_fin] at hxy
    exact hxy.mono (hB d _ X)
  · intro N X P p x y hN hP hp b h
    exact h.progression hN hP hp b

end Chowla.Transport
