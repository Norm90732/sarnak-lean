module

public import Chowla.Freeze.Cell
public import OAI.Combinatorics.Progressions.Nilpotent.NiltestBasepointNormalization
public import OAI.Combinatorics.Progressions.Polynomial.RankPolynomialFactorization
public import OAI.Combinatorics.Progressions.Polynomial.ScaledPolynomialDualBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Univariate polynomial orbits and frozen samples -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3 Finset
open scoped TensorProduct BigOperators

namespace Chowla.Freeze

abbrev wt (_i : Unit) : ℕ := 1

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

abbrev Poly := (D.filtration.realification.adaptedPolynomialFiltration wt).Group

/-- Integer values, viewed as a homomorphism on adapted logarithms. -/
def valAt (i : ℕ) : Poly D →* D.RealGroup :=
  (D.filtration.realification.polynomialOrbitEval wt (fun _ => (i:ℤ))).comp
    (D.filtration.realification.polynomialOrbitCoordinates wt).symm.toMonoidHom

def Bounded (a : D.RealGroup) (V : ℝ) : Prop :=
  ∀ i, |(D.basis.baseChange ℝ).repr a.coord i| ≤ V

def Rational (r : D.RealGroup) (V : ℝ) : Prop :=
  ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ V ∧
    (D.basis.baseChange ℝ).equivFun r.coord ∈ realDenominatorGrid q

def sample (Φ : D.Space → ℂ) (b : Poly D) (a₀ r₀ : D.RealGroup) (i : ℕ) : ℂ :=
  Φ (QuotientGroup.mk (a₀ * valAt D i b * r₀))

def Weighted (Φ : D.Space → ℂ) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ)
    (w : ℕ → ℂ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, w (a + t*j) * sample D Φ b a₀ r₀ (a + t*j)‖

variable {D}
variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Conclusion (T : D.Niltest wt) (b : Poly D) (H : ℝ) (ℓ : ℕ) (V : ℝ) : Prop :=
  ∃ a₀ r₀ : D.RealGroup, Bounded D a₀ V ∧ Bounded D r₀ V ∧ Rational D r₀ V ∧
    ∃ a t n : ℕ, 0 < t ∧ (t:ℝ) ≤ V ∧ 0 < n ∧ a + t*(n-1) < ℓ ∧ H/V ≤ n ∧
      V⁻¹ ≤ ‖𝔼 j ∈ range n, sample D T.observable b a₀ r₀ (a + t*j)‖

theorem unweighted {T : D.Niltest wt} {b : Poly D} {H V : ℝ} {ℓ : ℕ}
    (hw : Weighted D T.observable b H ℓ V (fun _ => 1)) :
    Conclusion T b H ℓ V := by
  simpa only [Weighted,Conclusion,one_mul] using hw

end Chowla.Freeze
