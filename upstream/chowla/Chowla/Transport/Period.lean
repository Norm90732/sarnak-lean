module

public import Chowla.Transport.Reindex
public import Chowla.Transport.UniformMaps

/-! # Quantitative rational extension of a residual coset -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s d p q : ℕ}
    {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification} {u v : ℝ}

def SmallGrid (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (u : ℝ)
    (r : Orbit F.realification) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ Real.exp u ∧ Gridded F e q r

lemma SmallGrid.mono (h : SmallGrid F e u r) (h' : u ≤ v) : SmallGrid F e v r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb.trans (Real.exp_le_exp.mpr h'),hr⟩

lemma SmallGrid.reindex (h : SmallGrid F e u r) (a c : ℕ) :
    SmallGrid F e u (F.realification.polynomialOrbitSubstitute
      (affineSub a c) (affine_degree a c) r) := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,hr.reindex a c⟩

lemma SmallGrid.progression_inv (h : SmallGrid F e u r) (b : Fin p) :
    SmallGrid F e u (progression F.realification p b r)⁻¹ := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨q,hq,hb,(hr.progression b).inv⟩

lemma SmallGrid.quality (h : SmallGrid F e u r) :
    Quality F e 1 ⌈Real.exp u⌉₊ 1 r := by
  obtain ⟨q,hq,hb,hr⟩ := h
  exact ⟨(quality_one F e 1 (one_le_ceil_exp _)).1,q,hq,
    Nat.cast_le.mp (hb.trans (Nat.le_ceil _)),hr⟩

def gridLoss (C : ℕ) (u : ℝ) := (u+1+C)^C + 1

lemma gridLoss_ge {C : ℕ} (hC : 2 ≤ C) (hu : 0 ≤ u) : u ≤ gridLoss C u := by
  have h₁ : u ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have h₂ : 1 ≤ u+1+C := by linarith [Nat.cast_nonneg (α := ℝ) C]
  exact h₁.trans ((le_self_pow₀ h₂ (by omega)).trans (le_add_of_nonneg_right zero_le_one))

theorem grid_product_uniform (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {r y : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u r → SmallGrid D.filtration D.basis u y →
    SmallGrid D.filtration D.basis (gridLoss C u) (r*y) := by
  obtain ⟨C,hC,h⟩ := Quality.product_uniform s
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u r y hD hr hy
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have hu' : u ≤ u+1 := le_add_of_nonneg_right zero_le_one
  have hx := h D zero_lt_one (hD.mono _ hu') (ceil_exp_le_exp_add_one hu)
    hr.quality hy.quality
  obtain ⟨q,hq,hb,ht⟩ := hx.2
  exact ⟨q,hq,(Nat.cast_le.mpr hb).trans (cap_upper C (hu.trans hu')),ht⟩

theorem period_extension (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) {u : ℝ}
    {R₀ r : Orbit D.filtration.realification},
    D.GeometryComplexityLE u →
    SmallGrid D.filtration D.basis u R₀ → SmallGrid D.filtration D.basis u r →
    ∀ {p : ℕ} (b : Fin p),
      let z := (progression D.filtration.realification p b R₀)⁻¹ * r
      SmallGrid D.filtration D.basis ((u+C)^C) z ∧
        ∀ a c : ℕ, SmallGrid D.filtration D.basis ((u+C)^C)
          (R₀ * D.filtration.realification.polynomialOrbitSubstitute
            (affineSub a c) (affine_degree a c) z) := by
  obtain ⟨K,hK,h⟩ := grid_product_uniform s
  let R : Polynomial ℕ := ((Polynomial.X + 1 + Polynomial.C K)^K + 1 + 1 + Polynomial.C K)^K + 1
  obtain ⟨C,hC,hR⟩ := exists_natPolynomial_eval_budget R
  refine ⟨C,hC,?_⟩
  intro L _ _ d D u R₀ r hD h₀ hr p b
  have hu := (Nat.cast_nonneg (α := ℝ) d).trans hD.1
  have h₁ := gridLoss_ge hK hu
  have h₂ : gridLoss K (gridLoss K u) ≤ (u+C)^C := by
    simpa only [R, gridLoss, Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom] using hR u hu
  have hz := h D hD (h₀.progression_inv b) hr
  refine ⟨hz.mono ((gridLoss_ge hK (hu.trans h₁)).trans h₂),?_⟩
  intro a c
  exact (h D (hD.mono _ h₁) (h₀.mono h₁) (hz.reindex a c)).mono h₂

end Chowla.Transport
