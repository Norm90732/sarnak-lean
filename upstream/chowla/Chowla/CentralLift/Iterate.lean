module

public import Chowla.CentralLift.Progress
public import Chowla.Lift.Density
public import Chowla.Paths.CentralStage
public import Chowla.Paths.PrimeIteration

/-! # Iteration with one fixed geometry and one fixed marking -/

@[expose] public section
noncomputable section
open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι} {S : Separation F} {N d J Y : ℝ}

def seed (d J : ℝ) := testCut arithmeticConst cutFraction d J
def sideSize (d : ℝ) := side arithmeticConst d / 2
def floorSize (d J : ℝ) := floorDeg arithmeticConst d (seed d J) / 2
def budget (d J : ℝ) := beta arithmeticConst d (seed d J) / 2
def Params (N d J : ℝ) :=
  24*(1+J)*seed d J ≤ (sideSize d)^3 ∧
    Round N (sideSize d) (floorSize d J) (seed d J) (budget d J) ∧
    N^(-(1:ℝ)/10) ≤ floorSize d J

theorem eventually_params :
    ∀ᶠ N : ℝ in atTop, ∀ d J : ℝ, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 →
      N^(-densityGap) ≤ 8*d → Params N d J := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  obtain ⟨A,hA,h⟩ := testCut_range arithmeticConst_pos cut_pos
  have hp := (bound_floorDeg hA 29 arithmeticConst_pos).div (by norm_num : (0:ℝ) < 2)
  have hl : densityGap * ((24 + 8 * 29 : ℕ) : ℝ) < 1/10 := by
    unfold densityGap; norm_num
  filter_upwards [eventually_central_stage arith_ge cut_pos cut_small.1 hg,
    hp.absorb hl] with N hstage hmin
  intro d J hd hd' hj hj' hlo
  obtain ⟨h₁,h₂⟩ := hstage d J hd hd' hj hj' hlo
  refine ⟨h₁,h₂,?_⟩
  have hm := hmin d _ (h d J hd hd' hj hj') hlo
  simpa only [neg_div,floorSize,seed] using hm

/-- Fixed geometric margins. All reference the original data. -/
structure Fits (S : Separation F) : Prop where
  hN : 1 ≤ F.pos.N
  hbig : 2 ≤ F.pos.N^((3:ℝ)/10000)
  hsmall : F.start.Small (F.grow (F.start.outer (F.start.radii F.start.initial 11)))
  hwidth : (Chowla.Clusters.width F.limit : ℝ) ≤ F.pos.N^((4:ℝ)/100)
  hj : (F.J : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hpacking : (F.start.packConst (F.start.radii F.start.initial 11) : ℝ) ≤ F.pos.N^((9:ℝ)/10)
  hmovement : 2*(F.start.moveConst (F.start.outer (F.start.radii F.start.initial 11)) : ℝ) ≤
    F.pos.N^((9:ℝ)/10)
  hbad : ∀ x, ((S.bad x).card : ℝ) ≤ F.pos.N^((9:ℝ)/10) / 2

variable [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α} {V : ℕ → Finset α}

/-- The geometric costs enter only through a single size check. -/
theorem iterate (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (n : ℕ) (hn : (n:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F.Progress n G ∧
      ∃ U' W' V', Paths.Ready Y F.pos.P G d (seed d F.J₀) U' W' V' := by
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp (zero_lt_one.trans_le h.hN)
  have hs := testCut_small arith_ge hd hd' cut_pos cut_small.2 (Nat.cast_nonneg F.J₀)
  have hb := beta_pos arithmeticConst_pos hd hs.1
  have hsize : Sized F.start (seed d F.J₀) (supply (sideSize d) (budget d F.J₀)) := by
    have hr := hp.2.1
    unfold Round at hr
    exact StageParams.central_sized (F := F.start) hr h.hN h.hbig h.hsmall
      h.hwidth h.hj h.hpacking h.hmovement
  have hroom := central_room (S.marks 1 one_pos 0) h.hN h.hbig h.hwidth h.hbad
  have hfew : (S.marks 1 one_pos 0).Few := by
    intro x
    change 2 * ((S.bad x).card:ℝ) ≤ F.pos.N^((9:ℝ)/10)
    linarith [h.hbad x]
  apply hprep.iterate hpos hsym hP F.Progress (Geometry.Progress.initial F E)
    (fun _ _ _ hi hg => Geometry.Progress.sub hi hg) n hn
  intro j hj G hG hs' ht U' W' V' hr
  exact ht.advance S (he.sub hG) hsize hfew hroom hs' (hpos.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hp.1 hp.2.1

end Chowla.CentralLift
