module

public import Chowla.Subdirect.Orbit
public import Chowla.Subdirect.Projection
public import Chowla.Terminal.Coordinate
public import Chowla.Lift.Raw

/-! # Projected two-step edge before choosing a common automorphism -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Subdirect
open scoped TensorProduct Classical

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d}

def horiz (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → Fin F.k → ℝ :=
  orbitV F φ A.orbit.log

def vertical (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (A : Nil G) : ℕ → ℝ :=
  orbitZ F φ A.orbit.log

/-- This is a single edge. The frame is fixed before selecting the edge. -/
def Projected (F : Frame G.L d) (h u p q : ℕ) (A T : Nil G) (Q r : ℝ) : Prop :=
  ∃ φ : G.L ≃ₗ⁅ℚ⁆ G.L,
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8) ∧
    (∀ i j, rationalLogHeight (G.model.basis.repr (φ.symm (G.model.basis i)) j) ≤ (r+2)^8) ∧
    ∃ b₀ : ℕ, 0 < b₀ ∧ (b₀:ℝ) ≤ exp ((r+2)^120) ∧ ∃ c D,
      Nonempty (Lift.Poly.RawEdge F.bracket (2*s) b₀ (horiz F .refl A) (horiz F φ T)
        (vertical F .refl A) (vertical F φ T) p q c D
        (exp ((r+2)^120)) ((u:ℝ)/q) ((h:ℝ)/Q))

end Chowla.Terminal
