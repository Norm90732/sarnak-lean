module

public import Chowla.Subdirect.Factors
public import Chowla.Terminal.Linked

/-! # Projection of a linked comparison to an explicit two-step edge -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Chowla.Direct Chowla.StepDrop Chowla.Pair Chowla.Terminal Chowla.PrimeTwist.Spectrum
open scoped TensorProduct Classical

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

namespace Chowla.Subdirect

variable {s d b m q : ℕ} {G : Geometry s d} {E g R : JointPath G}
  {F : Frame G.L d} {φ : G.L ≃ₗ⁅ℚ⁆ G.L} {T : Nil G} {i : Bool}

/-- Read a factorized orbit from one endpoint at a rational cofactor.
The shift b sits inside the affine pullback. The resulting endpoint
therefore uses the original time q t in both projected coordinates. -/
theorem endpoint (hs : 2 ≤ s) (ha : Aligned G (E*g*R) i b q T)
    {P : Factors (Fin F.k) ℤ s}
    (hP : ∀ t : ℚ, P.rv m t = F.realHorizontal (atTime φ i R (t-b)) ∧
      P.rwz m t = F.realScalar (atTime φ i R (t-b))) (t : ℚ) :
    let X := slow F φ i E b
    let u := F.realHorizontal (atTime φ i g (t-b))
    let a := F.realScalar (atTime φ i g (t-b))
    vectorEval (2*s) (horiz F (transport φ i) T) (q*(t:ℝ)) = X.v t + u + P.rv m t ∧
    coeffEval (2*s) (vertical F (transport φ i) T) (q*(t:ℝ)) =
      X.w t + a + F.bracket.apply (X.v t) u + P.rwz m t +
      F.bracket.apply (X.v t + u) (P.rv m t) := by
  have hd : DegreeLE wt (2*s) T.orbit.log :=
    fun α h => T.orbit.degreeLE α ((show s ≤ 2*s by omega).trans_lt h)
  have he : realificationLieHom (transport φ i).toLieHom
      (eval (fun _ => q*t) T.orbit.log) =
      lieBCH s (lieBCH s (atTime φ i E (t-b)) (atTime φ i g (t-b)))
        (atTime φ i R (t-b)) := by
    rw [← atTime_aligned φ ha,atTime_mul,atTime_mul]
  dsimp only
  rw [horiz, vertical, show (q:ℝ)*t = ((q*t:ℚ):ℝ) by simp,
    orbitV_eval _ _ _ hd,orbitZ_eval _ _ _ hd,he]
  simp only [F.realHorizontal_BCH (show 1 ≤ s by omega), F.realScalar_BCH hs,
    (hP t).1,(hP t).2,slow_v,slow_w, and_self]

end Chowla.Subdirect

namespace Chowla.Terminal
open Subdirect

variable {s d h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ}

/-- The automorphism and the single right denominator are the only
    parameters left to select before the graph partition. -/
theorem Linked.raw (hl : Linked G h u v p q A T (MarkedGraph.width h Q) r)
    (F : Frame G.L d) (hF : F.Bounds G.model.basis r)
    (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) (hs : 2 ≤ s)
    (hsr : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) : Projected F h u p q A T Q r := by
  obtain ⟨b,hb,hb',_,_,K,g,hsplit,hA,hT,φ,hid,hφ,hψ⟩ := hl
  obtain ⟨E,w,R,m,rfl,hE,hm,hm',hR,hw⟩ := hsplit
  have hr := (Nat.cast_nonneg s).trans hsr
  have hH : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  let n := m * F.common φ G.model.basis
  have hn : 0 < n := Nat.mul_pos hm (F.common_pos _ _)
  refine ⟨φ,hφ,hψ,n^2,pow_pos hn _,denom_bound hr hm' (F.common_bound φ hr hd hF hφ),?_⟩
  obtain ⟨P,hP⟩ := right_factors F φ b false hm hR
  obtain ⟨P',hP'⟩ := right_factors F φ b true hm hR
  -- Project before cancelling the middle element. This keeps each
  -- error of degree at most s until a single pair of factors is multiplied.
  have he : Matches F.bracket s n (horiz F .refl A) (horiz F φ T)
      (vertical F .refl A) (vertical F φ T) p q
      (slow F φ false E b) (slow F φ true E b) P P' := by
    intro t
    have h₁ := endpoint (φ := φ) hs hA hP t
    have h₂ := endpoint (φ := φ) hs hT hP' t
    dsimp only at h₁ h₂
    rw [atTime_middle φ hid hw] at h₁
    exact ⟨_,_,h₁.1,h₂.1,h₁.2,h₂.2⟩
  refine he.raw hn ?_
  intro t ht
  have ht' : |t-b| ≤ 2 * MarkedGraph.width h Q :=
    shifted_near hQ hq hb hb' ht
  have h₁ := slow_bounded hH hE hr hd hF hφ false ht'
  have h₂ := slow_bounded hH hE hr hd hF hφ true ht'
  have h₃ := Factors.smooth_small F.bracket _ _ hF.bracket
    (windowCost_nonneg s d r) h₁ h₂
  have hbnd := final_bound hr hsr hd F.hk.le
  exact ⟨fun i => (h₃.1 i).trans hbnd,h₃.2.trans hbnd⟩

end Chowla.Terminal
