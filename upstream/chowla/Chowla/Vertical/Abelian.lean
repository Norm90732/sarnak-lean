module

public import Chowla.Vertical.Combination
public import Chowla.Vertical.Scalar
public import Chowla.Vertical.Statement
import Mathlib.Tactic.Ring

/-! # The scalar polynomial in an abelian central mode -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff


open Module NilpotentLieBCHGroup

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

theorem abelian_mode (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0) (k : Fin d → ℤ)
    {t : Nil G} (ht : Mode G G.model.basis k t) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ s ∧ ∀ n : ℤ,
      t.eval (fun _ => n) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (P.eval (n:ℝ)) := by
  classical
  let m i := Central.period G.model (G.model.basis i)
  let e := G.model.basis.baseChange ℝ
  let L : (ℝ ⊗[ℚ] G.L) →ₗ[ℝ] ℝ := ∑ i, ((k i:ℝ) / m i) • e.coord i
  have hL (v : ℝ ⊗[ℚ] G.L) : L v = ∑ i, (k i:ℝ) * (e.repr v i / m i) := by
    simp only [L,LinearMap.sum_apply,LinearMap.smul_apply,Basis.coord_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hobs (g : G.model.RealGroup) :
      t.observable (QuotientGroup.mk g) =
        t.observable (QuotientGroup.mk (1 : G.model.RealGroup)) * Sieve.ePhase (L g.coord) := by
    let a (i : Fin d) := e.repr g.coord i / m i
    have hcoord : (∑ i, a i • Central.direction G.model (G.model.basis i)) = g.coord := by
      refine (sum_congr rfl (fun i _ => ?_)).trans (e.sum_repr _)
      have hm : (m i : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Central.period_pos G.model (G.model.basis i)).ne'
      rw [Central.direction_eq,smul_smul,show a i = e.repr g.coord i / m i from rfl,
        div_mul_cancel₀ _ hm]
      exact congrArg (fun w => e.repr g.coord i • w) (Basis.baseChange_apply ℝ G.model.basis i).symm
    have hh := ht.sum_character (fun i => hcomm (G.model.basis i)) a univ
      (QuotientGroup.mk (1 : G.model.RealGroup))
    rw [hcoord,show (⟨g.coord⟩ : G.model.RealGroup) = g from rfl,
      MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] at hh
    rw [hh,hL,mul_comm]
    exact rfl
  obtain ⟨P,hP,he⟩ := scalar_orbit (L.restrictScalars ℚ) t.orbit.log t.orbit.degreeLE
  refine ⟨P,hP,fun n => ?_⟩
  rw [RationalFilteredNilmanifold.Niltest.eval,hobs,
    NilpotentLieFiltration.polynomialOrbitEval_coord,← he]
  rfl

theorem many_abelian (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p) (hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0)
    (hq : modeCost p ≤ q) :
    D.Many (exp q) (fun u f => ∃ P, Chowla.Abelian.Test s D.h u (exp q) P f) := by
  have hv (i j : Fin d) : rationalLogHeight (G.model.basis.repr (G.model.basis i) j) ≤ p := by
    rw [Basis.repr_self_apply]
    split <;> simpa [rationalLogHeight] using (zero_le_one.trans hp)
  obtain ⟨k,_,hk⟩ := many_modes hd hy h hp hG le_rfl G.model.basis
    (fun i => hcomm (G.model.basis i)) hv hq
  apply hk.map
  rintro u f _ ⟨t,ht,hm⟩
  obtain ⟨P,hP,he⟩ := abelian_mode hcomm k hm
  obtain ⟨l,r,m,hl,hr,ht',hpos,hb,ψ,hper,hunit,hf⟩ := ht.data
  let z := t.observable (QuotientGroup.mk (1:G.model.RealGroup))
  have hz : ‖z‖ ≤ 1 := (t.norm_le _).trans (by exact_mod_cast ht.norm)
  refine ⟨P,hP,l,r,m,hl,hr,ht',hpos,hb,fun n => ψ n * z,?_,?_,?_⟩
  · intro n
    exact congrArg (fun w => w*z) (hper n)
  · intro n
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans (hunit n)
  · intro n
    simp only [hf n,he,Int.cast_natCast,z,mul_assoc]

end Chowla.Vertical

