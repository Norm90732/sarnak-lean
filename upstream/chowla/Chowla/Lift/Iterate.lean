module

public import Chowla.Lift.Density
public import Chowla.Lift.Finish
public import Chowla.Lift.Radius
public import Chowla.Paths.PrimeIteration

/-! # Iterating the scalar lift and descending to the prescribed frequencies -/

@[expose] public section

namespace Chowla.Lift

open Filter Finset Chowla.Paths Chowla.PrimeTwist.Spectrum
noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α] {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α} {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ} {k : ℕ}

/-- All steps use the same side, degree, and path thresholds. -/
def LiftParams (N δ : ℝ) :=
  Round N (side arithmeticConst (δ/8) / 2) (floorDeg arithmeticConst (δ/8) (cutoff δ) / 2)
    (cutoff δ) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

def strong (δ : ℝ) :=
  supply (side arithmeticConst (δ/8) / 2) (beta arithmeticConst (δ/8) (cutoff δ) / 2)

theorem eventually_params : ∀ᶠ N : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    N ^ (-densityGap) ≤ δ → LiftParams N δ := by
  have hg : densityGap * 1557 < 1/20000 := by unfold densityGap; norm_num
  filter_upwards [eventually_stage arith_ge cut_pos cut_small.1 hg] with N hN
  intro δ hd hd' hl
  exact hN (δ/8) 0 (by positivity) (by linarith) le_rfl (by linarith) (by linarith)

theorem iterate (hk : 0 < k) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hsym : Balanced E) (hH : 0 < H)
    (hφ : Phase E φ k (1/(10*H)))
    (hP : 0 < P.card) (hn : (rounds Y : ℝ)*stageLoss P.card ≤ totalLoss P.card)
    (hseed : Sized (frame hp k hH φ) (cutoff δ) (strong δ))
    (hparams : LiftParams P.card δ)
    (hprep : Prepared Y P E (δ/8) (cutoff δ) U W V) :
    ∃ G : Edges α, G ≤ E ∧ Progress (frame hp k hH φ) (cutoff δ) (strong δ) (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' := by
  have hs := cutoff_bounds hd hd'
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs.1
  let F := frame hp k hH φ
  let T := Progress F (cutoff δ) (strong δ)
  have hi : T 0 E := Progress.initial hseed (frame_respects hp hH hφ)
  have hsub : ∀ ⦃i G L⦄, T i G → L ≤ G → T i L :=
    fun _ _ _ ht he => Progress.sub ht he
  have hstep := hprep.iterate hp hsym hP T hi hsub (rounds Y) hn
  suffices h : ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ T (rounds Y) G ∧
      ∃ U' W' V', Paths.Ready Y P G (δ/8) (cutoff δ) U' W' V' by
    obtain ⟨G,hG,_,ht,hr⟩ := h
    exact ⟨G,hG,ht,hr⟩
  apply hstep
  intro j _ G hG hsym' ht U' W' V' hr
  exact Progress.advance ht hk hsym' (hp.sub hG) hr.design (half_pos hb)
    hr.majorant hs.2 hparams

theorem descend (hd : 0 < δ) (hd' : δ ≤ 1)
    (hp : Positions E X P Y Q) (hH : 1 ≤ H)
    (hparams : LiftParams P.card δ) (hdeg : (P.card:ℝ)^(-(1:ℝ)/10) ≤ degree δ)
    (ht : Terminal.{u} Y Q P k) (G : Edges α) (hle : G ≤ E)
    (hpr : Progress (frame hp k (zero_lt_one.trans_le hH) φ) (cutoff δ) (strong δ) (rounds Y) G)
    (hr : Paths.Ready Y P G (δ/8) (cutoff δ) U W V) :
    Synchronized E univ X φ P k Y Q (1/(10*H)) (maxDen k (degree δ))
      (errorBound k (degree δ)) (retained k (degree δ)) := by
  have hs := (cutoff_bounds hd hd').1
  have hb := beta_pos arithmeticConst_pos (by positivity : 0 < δ/8) hs
  have hle' := side_le_one arith_ge (by positivity : 0 < δ/8) (by linarith)
  obtain ⟨m,ψ,hm,hψ,hphase⟩ := hpr.final
  apply Synchronized.larger (U := V 4) _ hle (subset_univ _)
  unfold LiftParams Round at hparams
  exact ht (hp.sub hle) hH hphase hm hψ hr.design (by linarith)
    hparams.small hs (half_pos hb) hdeg

end
end Chowla.Lift
