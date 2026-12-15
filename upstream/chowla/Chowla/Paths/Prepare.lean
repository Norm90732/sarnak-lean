module

public import Chowla.Paths.Four
public import Chowla.Paths.Stable

/-! # Finite construction of the subgraph for polynomial and central lifting -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

/-- The pruning threshold between the two distinguished sides. -/
def side (C d : ℝ) := d * kappa C d / 100

/-- Normalized four-step path bound. -/
def beta (C d σ : ℝ) := pathThreshold (kappa C d) σ

/-- The threshold for each successive layer. -/
def floorDeg (C d σ : ℝ) := min (side C d) (beta C d σ / 1000)

/-- The upper endpoint of the small region in the prefix argument. -/
def width (C d σ : ℝ) := floorDeg C d σ / (8 * C)

/-- Numerical input to the finite construction. -/
structure Admissible (w C ε d σ r B : ℝ) : Prop where
  dpos : 0 < d
  sigpos : 0 < σ
  rpos : 0 < r
  small : r ^ 2 ≤ d ^ 2
  base : ε ≤ d
  noise : 2 * ε ≤ r ^ 2
  trace : 8 * C * ε ≤ r ^ 4
  cutError : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2
  atom : w ≤ width C d σ
  pruneNoise : 8 * ε ≤ floorDeg C d σ
  cap : 8 * B ≤ floorDeg C d σ * width C d σ
  loss : B ≤ floorDeg C d σ

variable {w C ε d σ r B : ℝ}

theorem side_pos (hc : 0 < C) (hd : 0 < d) : 0 < side C d :=
  div_pos (mul_pos hd (kappa_pos hc hd)) (by norm_num)

theorem beta_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) : 0 < beta C d σ :=
  pathThreshold_pos (kappa_pos hc hd) hs

theorem floorDeg_pos (hc : 0 < C) (hd : 0 < d) (hs : 0 < σ) :
    0 < floorDeg C d σ :=
  lt_min (side_pos hc hd) (div_pos (beta_pos hc hd hs) (by norm_num))

theorem width_mul (hc : 0 < C) (d σ : ℝ) : 8 * C * width C d σ = floorDeg C d σ := by
  exact mul_div_cancel₀ _ (by positivity : 8 * C ≠ 0)

theorem floorDeg_beta (C d σ : ℝ) : 1000 * floorDeg C d σ ≤ beta C d σ := by
  have h : floorDeg C d σ ≤ beta C d σ / 1000 := min_le_right _ _
  linarith

theorem Admissible.budget (h : Admissible w C ε d σ r B) (hc : 0 < C) :
    Budget w C ε (floorDeg C d σ) (width C d σ) B := by
  have hd := floorDeg_pos hc h.dpos h.sigpos
  have hw : 0 < width C d σ := div_pos hd (by positivity)
  exact ⟨hd, hw.le, h.atom, (width_mul hc d σ).le, h.pruneNoise, h.cap⟩

/-- A.25–A.26. Build all distinguished sets and the fixed induced graph
before any external deletions. Stable.iterate accepts adaptive choices of
the subsequent subgraphs, with the single total budget B. -/
theorem prepare {α : Type*} [Fintype α] [DecidableEq α] {T : α → α → ℝ}
    (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hs : Admissible w C ε d σ r B) :
    ∃ U W : Finset α, let V := layer w T (floorDeg C d σ) (U ∪ W)
      Stable w C ε (side C d) (floorDeg C d σ) (width C d σ) B σ (beta C d σ)
        (cut T (V 4)) U W V := by
  obtain ⟨A,ha,hdeg,hpaths⟩ := four_step ht hw hcomp hm0 hm hs.dpos hdens
    hs.rpos hs.small hs.base hs.noise hs.trace hs.sigpos hs.cutError
  have hc : 0 < C := zero_lt_one.trans_le hcomp.Cpos
  have ht0 := side_pos hc hs.dpos
  have hsmall : 5 * side C d ≤ d * kappa C d := by unfold side at ht0 ⊢; linarith
  obtain ⟨U,hU,W,_,hu,hw',huw,hwu⟩ := bipartite ht hw hm hs.dpos.le ht0.le ha hdeg hsmall
  have hp : PathBound w T U σ (beta C d σ) :=
    fun s hs' t ht' => hpaths s (hs'.trans hU) t (ht'.trans hU)
  have hb := hs.budget hc
  have hdb : 32 * floorDeg C d σ ≤ beta C d σ := by
    linarith [floorDeg_beta C d σ,hb.dpos]
  have hdt : floorDeg C d σ ≤ side C d := min_le_left _ _
  refine ⟨U, W, build_design ht hm hb.dpos hdt hdb hu hw' huw hwu hp,
    hcomp.mono (cut_le ht _), hb, ?_⟩
  linarith [hb.small hcomp.Cpos, hb.dpos, hs.loss, floorDeg_beta C d σ]

end Chowla.Paths
