module

public import Chowla.OrbitReduction.Triangular
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.GroupTheory.Coset.Basic

/-! # Reducing one coordinate without changing earlier coordinates -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] [Module ℝ M] {s d : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}
  {b : Basis (Fin d) ℝ M} {Γ : Subgroup F.Group} {ω : Fin d → ℕ} {B : ℝ}

/-- A sorted basis indexed by layer, with a common step along all axes
contained in the given subgroup. -/
structure Grid (F : NilpotentLieFiltration M s) (b : Basis (Fin d) ℝ M)
    (Γ : Subgroup F.Group) (ω : Fin d → ℕ) (B : ℝ) : Prop where
  pos : 0 < B
  sorted : Monotone ω
  enters : ∀ j (t : ℝ), t • b j ∈ F.layer (ω j)
  zero : ∀ k j, ω j < k → ∀ v ∈ F.layer k, b.repr v j = 0
  step : ∀ (j : Fin d) (n : ℤ), (⟨((n:ℝ)*B) • b j⟩ : F.Group) ∈ Γ

def Same (Γ : Subgroup F.Group) (p q : F.PolynomialOrbit w) : Prop :=
  ∀ x : σ → ℤ, (QuotientGroup.mk (F.polynomialOrbitEval w x p) : F.Group ⧸ Γ) =
    QuotientGroup.mk (F.polynomialOrbitEval w x q)

def coord (b : Basis (Fin d) ℝ M) (p : F.PolynomialOrbit w) (α : σ →₀ ℕ) (j : Fin d) :=
  b.repr (coefficients p.log α) j

omit [Module ℝ M] in
theorem Same.trans {p q r : F.PolynomialOrbit w} (h : Same Γ p q) (h' : Same Γ q r) :
    Same Γ p r := fun x => (h x).trans (h' x)

omit [Module ℝ M] in
theorem Same.refl (Γ : Subgroup F.Group) (p : F.PolynomialOrbit w) :
    Same Γ p p := fun _ => rfl

theorem round_coeff (hB : 0 < B) (t : ℝ) : ∃ z : ℤ, |t + (z:ℝ) * B| ≤ B := by
  refine ⟨-⌊t/B⌋,?_⟩
  rw [Int.cast_neg, neg_mul, ← sub_eq_add_neg]
  have h := (le_div_iff₀ hB).mp (Int.floor_le (t/B))
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  linarith [(div_lt_iff₀ hB).mp (Int.lt_floor_add_one (t/B))]

namespace Grid

theorem coord_mul (H : Grid F b Γ ω B) (p q : F.PolynomialOrbit w)
    {j i : Fin d} (h : ∀ α, coefficients q.log α ∈ F.layer (ω j))
    (hi : i ≤ j) (α : σ →₀ ℕ) :
    coord b (p*q) α i = coord b p α i + coord b q α i := by
  have hz := H.zero (ω j + 1) i (Nat.lt_succ_of_le (H.sorted hi))
    _ (log_mul_remainder p q h α)
  rw [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] at hz
  exact sub_eq_zero.mp hz

theorem same_shift (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (z : ℤ) (α : σ →₀ ℕ)
    (hv : ((z:ℝ)*B) • b j ∈ F.layer (Finsupp.weight w α)) :
    Same Γ (p * shift F w α (((z:ℝ)*B) • b j) hv) p := by
  intro x
  rw [map_mul]
  apply QuotientGroup.mk_mul_of_mem
  let m := α.prod fun i n => x i ^ n
  have he : F.polynomialOrbitEval w x (shift F w α (((z:ℝ)*B) • b j) hv) =
      (⟨(((m*z:ℤ):ℝ)*B) • b j⟩ : F.Group) := by
    apply NilpotentLieBCHGroup.ext
    rw [eval_shift]
    change m • (((z:ℝ)*B) • b j) = (((m*z:ℤ):ℝ)*B) • b j
    rw [← Int.cast_smul_eq_zsmul ℝ m, Int.cast_mul, mul_assoc, mul_smul (m:ℝ)]
  rw [he]
  exact H.step _ _

/-- One correction controls one monomial in a chosen coordinate.
It preserves all earlier coordinates and all other monomials in this one. -/
theorem move (H : Grid F b Γ ω B) (p : F.PolynomialOrbit w)
    (j : Fin d) (α : σ →₀ ℕ) :
    ∃ q : F.PolynomialOrbit w, Same Γ q p ∧ |coord b q α j| ≤ B ∧
      ∀ β i, i ≤ j → (i ≠ j ∨ β ≠ α) → coord b q β i = coord b p β i := by
  classical
  by_cases hw : Finsupp.weight w α ≤ ω j
  · obtain ⟨z,hz⟩ := round_coeff H.pos (coord b p α j)
    let v := ((z:ℝ)*B) • b j
    have hv : v ∈ F.layer (ω j) := H.enters j _
    let r := shift F w α v (F.antitone hw hv)
    have hr : ∀ β, coefficients r.log β ∈ F.layer (ω j) :=
      F.monomial_mem_polynomialLayer _ α hv
    refine ⟨p*r,H.same_shift p j z α _,?_,?_⟩
    · rw [H.coord_mul p r hr le_rfl α]
      simpa [coord,r,v] using hz
    · intro β i hi h
      rw [H.coord_mul p r hr hi β]
      suffices hzero : coord b r β i = 0 by rw [hzero,add_zero]
      by_cases hβ : β = α
      · have hij := h.resolve_right (not_not.mpr hβ)
        simp [coord,r,v,hβ,hij]
      · simp [coord,r,hβ]
  · refine ⟨p,Same.refl Γ p,?_,fun _ _ _ _ => rfl⟩
    have h := (F.adapted_iff_coefficients w p.log).mp p.adapted α
    rw [coord,H.zero _ _ (lt_of_not_ge hw) _ h,abs_zero]
    exact H.pos.le

end Grid
end Chowla.OrbitReduction
