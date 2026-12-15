module

public import Chowla.Subdirect.Projected
public import Chowla.Subdirect.Samples
public import Chowla.Terminal.Pair

/-! # Evaluation at a rational cofactor -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Chowla.Subdirect

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d b q : ℕ} {G : Geometry s d}

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {M : Type*}
  [LieRing M] [LieAlgebra ℚ M] {A : NilpotentLieFiltration L s}

def qval (g : PolyGroup A) (t : ℚ) : L := eval (fun _ => t) g.coord.val

theorem qval_mul (g h : PolyGroup A) (t : ℚ) :
    qval (g*h) t = lieBCH s (qval g t) (qval h t) := by
  let f := (evalLie (fun _ : Unit => t) (L := L)).comp (A.adaptedLieSubalgebra wt).incl
  exact map_lieBCH f s g.coord h.coord

theorem qval_pull (g : PolyGroup A) (b q : ℕ) (t : ℚ) :
    qval (pull A (↑(q*b) : ℚ) q g) (t-b) = qval g (q*t) := by
  rw [qval, pull_log, eval_substitute, qval]
  have he (i : Unit) :
      MvPolynomial.aeval (R := ℚ) (fun _ : Unit => t-b) (lin (q*b) q i) = (q:ℚ)*t := by
    simp [lin]
    ring
  push_cast
  simp_rw [he]

theorem qval_degree (g : PolyGroup A) :
    DegreeLE wt s g.coord.val :=
  ((A.polynomialOrbitCoordinates wt).symm g).degreeLE

variable (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- The first projection is unchanged and the second is postcomposed with φ. -/
def select (i : Bool) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ⁅ℝ⁆ (ℝ ⊗[ℚ] G.L) :=
  (realificationLieHom (transport φ i).toLieHom).comp (realificationLieHom (evaluate G.L i))

def atTime (i : Bool) (g : JointPath G) (t : ℚ) := select φ i (qval g t)

theorem atTime_mul (i : Bool) (g h : JointPath G) (t : ℚ) :
    atTime φ i (g*h) t = lieBCH s (atTime φ i g t) (atTime φ i h t) := by
  rw [atTime,qval_mul]
  exact map_lieBCH (realLieHomToRat (select φ i)) s _ _

theorem atTime_middle {K : LieSubalgebra ℚ (Bool → G.L)} (hid : Identifies K φ)
    {g : JointPath G} (hg : Inside (square G) K g) (t : ℚ) :
    atTime φ false g t = atTime φ true g t := by
  have hx : qval g t ∈ realificationLieSubalgebra K := by
    rw [qval,Chowla.OrbitNet.univariate_sum _ (qval_degree g), map_sum]
    apply (realificationLieSubalgebra K).toSubmodule.sum_mem
    intro j _
    rw [eval_monomial, ← Rat.cast_smul_eq_qsmul ℝ]
    exact (realificationLieSubalgebra K).smul_mem _ (hg _)
  have hi (x : ℝ ⊗[ℚ] G.L) :
      realificationLieHom (transport φ false).toLieHom x = x := by
    induction x using TensorProduct.inductionOn with
    | tmul t x => rfl
    | add x y hx hy => rw [map_add,hx,hy]
  exact (hi _).trans (hid _ hx)

theorem atTime_aligned {g : JointPath G} {i : Bool} {T : Nil G}
    (ha : Aligned G g i b q T) (t : ℚ) :
    atTime φ i g (t-b) =
      realificationLieHom (transport φ i).toLieHom
        (eval (fun _ => q*t) T.orbit.log) := by
  have he := congrArg (eval (fun _ : Unit => t-b)) ha
  rw [eval_map] at he
  exact congrArg (realificationLieHom (transport φ i).toLieHom)
    (he.trans (qval_pull (traj G.model T) b q t))

end Chowla.Subdirect
