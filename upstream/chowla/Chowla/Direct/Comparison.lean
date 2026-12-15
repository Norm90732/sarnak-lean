module

public import Chowla.Direct.Fiber
public import Chowla.Direct.Assemble

/-! # Local comparison for the complete bundle of sparse witnesses -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open Real (log exp exp_pos exp_le_exp)
open scoped TensorProduct

namespace Chowla.Direct

open Minimax (Track track testSize testSize_bounds)
open ProductScale

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- The native local comparison for fixed degree and kernel dimension
controls the product tracks with an explicit logarithmic budget. -/
theorem bundle_comparison {s s₀ k C : ℕ}
    (hc : LocalLift.Comparison (max s s₀) k C) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) :
    BundleComparison s s₀ k C q₀ := by
  obtain ⟨d,hd,hbudget⟩ := ProductScale.bound q₀ hq₀
  refine ⟨d,hd,?_⟩
  intro q m hq hm p P H₀ H T hP hH hT hTp hL hL' hscale R hR k' hk F hF
  let x := initial q q₀ m
  let r := growth x
  have hb : total x ≤ p := hbudget hq hm
  obtain ⟨hx,hqx,h₀x,hmx⟩ := initial_bounds hq hq₀ m
  have hx0 : 0 ≤ x := by change 2 ≤ x at hx; linarith
  have hr : 2 ≤ r := hx.trans (le_growth x)
  obtain ⟨ht,hg⟩ := total_bounds hx
  have hp : 2 ≤ p := ht.trans hb
  obtain ⟨e,D,hD,⟨V⟩⟩ := assemble (le_max_left s s₀) hx0 hmx hqx R hR
  let E := F.raise (le_max_right s s₀)
  have hFx := hF.mono F.model h₀x
  have hE : E.model.GeometryComplexityLE r :=
    (F.raise_bound (le_max_right s s₀) hFx).mono _ (le_growth x)
  let W : Readout (track E) (track F) r :=
    (F.raisedReadout (le_max_right s s₀) hx0 hFx).mono (geometry hx0)
  let data := Fiber.data D E hr (hg.trans hb) hk hD hE
  let U := Fiber.productReadout D E hr hD hE
  obtain ⟨hK,hK'⟩ := liftedSize_bounds hx0 hqx h₀x
  have hprobe := hc (Fiber.space D E).model D.model (Fiber.projection D E) p hp data
    P H₀ H (liftedSize q q₀ x) T hP hH hK hT (hK'.trans (exp_le_exp.mpr hb))
    hTp hL hL' hscale
  obtain ⟨hQ,hQ',_⟩ := testSize_bounds q (exp_pos q₀).le
  intro g
  exact ⟨testSize q (exp q₀),hQ,hQ',
    U.transfer V W (K := liftedSize q q₀ x) le_rfl hprobe g⟩

end Chowla.Direct
