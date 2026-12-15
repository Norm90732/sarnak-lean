module

public import Chowla.Subdirect.QEval
public import Chowla.Subdirect.Window

/-! # Polynomial left and right factors of a linked comparison -/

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

variable {s d b m : ℕ} {G : Geometry s d} {H r : ℝ}
  (F : Frame G.L d) (φ : G.L ≃ₗ⁅ℚ⁆ G.L)

/-- Each row is evaluated on the untransformed endpoint. Its rational
matrix already incorporates the selected automorphism. -/
def observation (i : Bool) (j : Option (Fin F.k)) :
    (ℝ ⊗[ℚ] (Bool → G.L)) →ₗ[ℝ] ℝ :=
  (realForm (F.probe (transport φ i) j)).comp (realificationLieHom (evaluate G.L i)).toLinearMap

def values (i : Bool) (g : JointPath G) (j : Option (Fin F.k)) (n : ℕ) :=
  observation F φ i j (coefficients g.coord.val (Finsupp.single () n))

def block {ι R : Type*} [CommRing R] (s b : ℕ) (v : Option ι → ℕ → R) : Factors ι R s where
  u j := shifted s b (v (some j))
  z := shifted s b (v none)
  hu _ := shifted_degree _ _ _
  hz := shifted_degree _ _ _

theorem eval_some (i : Bool) (g : JointPath G) (j : Fin F.k) (t : ℚ) :
    coeffEval s (values F φ i g (some j)) t = F.realHorizontal (atTime φ i g t) j := by
  exact (coeffEval_apply (observation F φ i (some j)) _ (qval_degree g) t).trans
    (F.real_probe_some (transport φ i) j (realificationLieHom (evaluate G.L i) (qval g t)))

theorem eval_none (i : Bool) (g : JointPath G) (t : ℚ) :
    coeffEval s (values F φ i g none) t = F.realScalar (atTime φ i g t) := by
  exact (coeffEval_apply (observation F φ i none) _ (qval_degree g) t).trans
    (F.real_probe_none (transport φ i) (realificationLieHom (evaluate G.L i) (qval g t)))

def slow (i : Bool) (g : JointPath G) (b : ℕ) :=
  block s b (values F φ i g)

theorem slow_v (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).v t = F.realHorizontal (atTime φ i g (t-b)) := by
  funext j
  refine (shifted_eval s b (values F φ i g (some j)) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_some F φ i g j (t-b)

theorem slow_w (i : Bool) (g : JointPath G) (t : ℚ) :
    (slow F φ i g b).w t = F.realScalar (atTime φ i g (t-b)) := by
  refine (shifted_eval s b (values F φ i g none) (RingHom.id ℝ) t).trans ?_
  simpa only [Rat.cast_sub,Rat.cast_natCast,RingHom.id_apply] using eval_none F φ i g (t-b)

variable {F φ}

theorem slow_bounded {g : JointPath G} (hH : 0 < H)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp r) g) (hr : 0 ≤ r) (hd : (d:ℝ) ≤ r) (hF : F.Bounds G.model.basis r)
    (hφ : ∀ i j, rationalLogHeight (G.model.basis.repr (φ (G.model.basis i)) j) ≤ (r+2)^8)
    (i : Bool) {t : ℝ} (ht : |t-b| ≤ 2*H) :
    (slow F φ i g b).SmallAt t (windowCost s d r) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      |values F φ i g j n| * H^n ≤ slowCost d r :=
    realForm_scaled _ (F.probe_bound _ hr hd hF (transport_bound hr hφ i) j) (by positivity)
      (fun a => proj_slow hH hE i a n)
  have hv (j) : |(shifted s b (values F φ i g j)).eval t| ≤ windowCost s d r := by
    rw [show (shifted s b (values F φ i g j)).eval t = _ from
      shifted_eval _ _ _ (RingHom.id ℝ) _]
    exact shifted_value_bound hH (slowCost_nonneg _ _) (h j) ht
  exact ⟨fun j => hv (some j),hv none⟩

theorem integer_eval {v : ℕ → ℝ} {z : ℕ → ℤ} (hz : ∀ n, v n = (z n:ℝ)/m) (t : ℚ) :
    (shifted s b z).eval₂ (Int.castRingHom ℝ) (t:ℝ) / m = coeffEval s v ((t-b:ℚ):ℝ) := by
  rw [shifted_eval, Rat.cast_sub, Rat.cast_natCast, coeffEval, coeffEval, Finset.sum_div]
  simp only [hz, div_mul_eq_mul_div, Int.coe_castRingHom]

variable (F φ)

/-- Shift by an integer before multiplying the rational factors. This
preserves the common denominator of the projected coefficients. -/
theorem right_factors (b : ℕ) (i : Bool) {g : JointPath G} (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m g) :
    ∃ P : Factors (Fin F.k) ℤ s, ∀ t : ℚ,
      P.rv (m*F.common φ G.model.basis) t = F.realHorizontal (atTime φ i g (t-b)) ∧
      P.rwz (m*F.common φ G.model.basis) t = F.realScalar (atTime φ i g (t-b)) := by
  have h (j : Option (Fin F.k)) (n : ℕ) :
      ∃ a : ℤ, values F φ i g j n = (a:ℝ)/(m*F.common φ G.model.basis : ℕ) :=
    F.probe_grid φ i j hm (fun a => proj_grid hm hV i a n)
  choose z hz using h
  refine ⟨block s b z, fun t => ⟨?_,?_⟩⟩
  · funext j
    exact (integer_eval (s := s) (b := b) (hz (some j)) t).trans
      (eval_some F φ i g j (t-b))
  · exact (integer_eval (s := s) (b := b) (hz none) t).trans
      (eval_none F φ i g (t-b))

end Chowla.Subdirect
