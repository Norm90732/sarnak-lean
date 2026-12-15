module

public import OAI.Combinatorics.Progressions.Polynomial.AdaptedPolynomialSubstitution

/-! # Triangularity for a single lattice correction

We use the filtration by Lie layers on the whole polynomial Lie algebra.
A right correction in layer k affects the logarithm additively in the
quotient by layer k+1, coefficient by coefficient.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration OAI.Erdos3.VectorPolynomial
namespace Chowla.OrbitReduction

variable {M σ : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  {F : NilpotentLieFiltration M s} {w : σ → ℕ}

theorem log_mul_remainder (p q : F.PolynomialOrbit w) {k : ℕ}
    (h : ∀ α, coefficients q.log α ∈ F.layer k) (α : σ →₀ ℕ) :
    coefficients (p*q).log α - (coefficients p.log α + coefficients q.log α) ∈
      F.layer (k+1) := by
  let P : NilpotentLieFiltration (VectorPolynomial σ ℚ M) s := F.polynomialFiltration
  have hp : p.log ∈ P.layer 1 := by rw [P.one_eq_top]; exact Submodule.mem_top
  have hq : q.log ∈ P.layer k := h
  have hr := lieBCH_sub_add_mem P.lowerCentralSeries_eq_bot
    (P.layerIdeal (k+1)) p.log q.log (by
      change ⁅p.log, q.log⁆ ∈ P.layer (k+1)
      simpa only [Nat.add_comm 1 k] using P.lie_mem hp hq)
  change (p*q).log - (p.log + q.log) ∈ F.polynomialLayer (k+1) at hr
  simpa only [map_sub, map_add, Finsupp.sub_apply, Finsupp.add_apply] using hr α

/-- A monomial in a single adapted direction gives a valid orbit. -/
def shift (F : NilpotentLieFiltration M s) (w : σ → ℕ) (α : σ →₀ ℕ)
    (v : M) (h : v ∈ F.layer (Finsupp.weight w α)) : F.PolynomialOrbit w :=
  polynomialOrbitOfLog (monomial α v)
    ((F.mem_adaptedSubmodule w _).mp (F.monomial_mem_adaptedSubmodule w α h))

@[simp] theorem shift_log (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) :
    (shift F w α v h).log = monomial α v := rfl

theorem eval_shift (α : σ →₀ ℕ) (v : M)
    (h : v ∈ F.layer (Finsupp.weight w α)) (x : σ → ℤ) :
    (F.polynomialOrbitEval w x (shift F w α v h)).coord =
      (α.prod fun i n => x i ^ n) • v := by
  rw [polynomialOrbitEval_coord, shift_log, eval_monomial]
  simp only [Finsupp.prod, ← Int.cast_pow, ← Int.cast_prod, Int.cast_smul_eq_zsmul]

end Chowla.OrbitReduction
