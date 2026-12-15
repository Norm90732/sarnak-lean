module

public import Chowla.Ladder.Marked

/-! # A common envelope from the dyadic bounds -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The majorant at a start can be chosen simultaneously for all
dyadic intervals of starts that contain it. -/
theorem onDyadic_estimate {W : Waves} {f : Word} {Y ε : ℝ} {h : ℕ} (hy : 0 < Y)
    (he : ∀ x : ℝ, Y/16 ≤ x → x ≤ 4*Y →
      OnDyadic W f x h ∧ 1/R x ≤ ε) :
    Sliding.Estimate W f Y h ε := by
  let bounds (u : ℕ) := {v : ℝ | 0 ≤ v ∧ Sliding.Envelope W f u h v}
  let m (u : ℕ) := max 0 (sInf (bounds u))
  refine ⟨m,fun _ => le_max_left _ _,?_,?_⟩
  · intro u hu
    obtain ⟨hl,hu⟩ := mem_points.mp hu
    let x := min (u:ℝ) (4*Y)
    have hx : Y/16 ≤ x := le_min hl (by linarith)
    have hx' : u ∈ points x (2*x) := by
      refine mem_points.mpr ⟨min_le_left _ _,?_⟩
      unfold x
      rcases le_total (u:ℝ) (4*Y) with h|h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    obtain ⟨M,hn,hb,_⟩ := (he x hx (min_le_right _ _)).1
    have hn' : (bounds u).Nonempty := ⟨M u,hn u hx',hb u hx'⟩
    intro a ha l r hl hr
    exact (le_csInf hn' (fun v hv => hv.2 a ha l r hl hr)).trans (le_max_right _ _)
  · intro x hx hx'
    obtain ⟨⟨M,hn,hb,hs⟩,hh⟩ := he x hx hx'
    have hm : ∑ u ∈ points x (2*x), m u ≤ ∑ u ∈ points x (2*x), M u := by
      refine Finset.sum_le_sum fun u hu => max_le (hn u hu) ?_
      exact csInf_le (show BddBelow (bounds u) from ⟨0,fun _ hv => hv.1⟩)
        ⟨hn u hu,hb u hu⟩
    have hx'' : 0 < x := lt_of_lt_of_le (by positivity) hx
    exact hm.trans (hs.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end Chowla.Ladder
