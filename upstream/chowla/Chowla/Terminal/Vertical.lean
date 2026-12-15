module

public import Chowla.Terminal.Clean
public import Chowla.Terminal.ReductionStep
public import Chowla.MarkedGraph.Cases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Descent on a nonabelian model of one-dimensional center -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace Chowla.Terminal
open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Module Real
open Direct StepDrop Chowla.Pair
open scoped TensorProduct Classical

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {H p : ℝ}

open Finset Filter Levels MarkedGraph Ladder

variable {D : Scene} {V : Finset ℕ} {k l A : ℕ} {ι : Type*}

variable {a b B C : ℝ} {j : ℕ}

/-- Either a deficient projection or the eventual graph comparison
forces a common horizontal obstruction on many original tests. -/
theorem vertical_drop (hb : 0 < b) (s d k n A : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hel : Elimination (scenes a b B C j) s d)
    (hproj : Projection (scenes a b B C j) s d)
    (hc : Forbidden.AlignedBound s A) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  let l := (k+3)*n
  have hkl : k ≤ l := (Nat.le_add_right k 3).trans (Nat.le_mul_of_pos_right _ hn)
  let r := reserve (k+2) l A + 1
  obtain ⟨A',k',hpro⟩ := hproj r l (Nat.succ_pos _) (hk.trans hkl)
  obtain ⟨S₁,K₁,h₁⟩ := hel.drop k s r hk
  obtain ⟨S₂,K₂,h₂⟩ := hel.drop k A' k' hk
  refine ⟨max S₁ S₂,max K₁ K₂,?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1, h₁, h₂, hpro,
    clean (a:=a) (B:=B) (C:=C) (j:=j) hb s d (k+2) l A hc] with D hx h₁ h₂ hpro hclean
  intro G hG
  obtain ⟨V,f,T,E,hb',_,hl,ht,_,hg,hc'⟩ := hG.data
  have hgeom := GeometryComplexityLE.mono G.model hG.geometry (log_le_log (rate_pos ..) (rate_mono hx hkl))


  rcases hclean hgeom hG.center hg hc' with ho | ⟨E',hgraph,hlink⟩
  · exact (h₁ hb' hl ht ho).mono hx (le_max_left ..) (le_max_left ..)
  · have hLie := hG.nonabelian
    push Not at hLie
    have hobs := hpro T hLie hgeom hgraph hlink
    exact (h₂ hb' hl ht hobs).mono hx (le_max_right ..) (le_max_right ..)

end Chowla.Terminal

