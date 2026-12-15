module

public import Chowla.Terminal.Vertical
public import Chowla.Terminal.Roster
public import Chowla.Abelian.Assembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Induction with uniform degree and complexity losses -/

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

/-- The last step of the argument is uniform in the rational geometry
and in the number of vertices of the labelled graph. -/
structure Inputs (F : Filter Scene) : Prop where
  detector : ∀ s : ℕ, NativeDetector s
  vertical : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Chowla.Vertical.Reduction s c
  pair : ∀ s : ℕ, ∃ c : ℕ, 2 ≤ c ∧ Pair.Comparison s c
  scalar : ∀ d : ℕ, Lift.Poly.LipschitzTheorem.{0} (d+1) 1
  alignment : ∀ s : ℕ, 1 ≤ s → ∃ c : ℕ, 2 ≤ c ∧ Forbidden.AlignedBound s c
  projection : ∀ s d : ℕ, 2 ≤ s → Projection F s d
  elimination : ∀ s d : ℕ, 2 ≤ s → Elimination F s d

theorem Inputs.vertical_drop (h : Inputs (scenes a b B C j))
    (hb : 0 < b) (s d k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ S K : ℕ, ∀ᶠ D in scenes a b B C j,
      ∀ G : Geometry s d, VerticalGraph D G k n → Drop D d S K := by
  by_cases hs : 2 ≤ s
  · obtain ⟨c,_,hc⟩ := h.alignment s (by omega)
    exact Terminal.vertical_drop hb s d k n c hk hn
      (h.elimination s d hs) (h.projection s d hs) hc
  · exact ⟨0,0,Eventually.of_forall (fun _ _ hG => (hs hG.step).elim)⟩


theorem Inputs.descent (h : Inputs (scenes a b B C j))
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) :
    Descent (scenes a b B C j) := by
  intro s d k _
  obtain ⟨A,hA,hc⟩ := h.pair s
  obtain ⟨F,hF,hred⟩ := h.vertical s
  let K := ((k+1)*12+1)*F
  have hK : 1 ≤ K := Nat.mul_pos (Nat.succ_pos _) (by omega)
  obtain ⟨S,M,hv⟩ := h.vertical_drop (by linarith) s d K A hK (by omega)
  refine ⟨max s S,max K M,hK.trans (le_max_left ..),?_⟩
  filter_upwards [log_rad_tendsto.eventually_ge_atTop 1,hv,
    abelian_of_comparison hGRH ha hb hB hC j (s+1) K (h.scalar (s+1)),
    vertical_cases ha hb hB hC j s d A F k hF hred hc (h.detector s)]
    with D hx hv ha' hcases
  intro G hbad
  rcases hcases G hbad with hscalar | hdrop | ⟨G',hgraph⟩
  · exact (ha' hscalar).elim
  · exact hdrop.mono hx (le_max_left ..) (le_max_left ..)
  · exact (hv G' hgraph).mono hx (le_max_right ..) (le_max_right ..)

theorem all_descent (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (hb : 1000000 ≤ b)
    (h : ∀ (a B C : ℝ) (j : ℕ), 0 < a → b ≤ B → 0 < C → Inputs (scenes a b B C j)) :
    AllDescent b := by
  intro a B ha hB
  exact Eventually.of_forall fun j C hC =>
    (h a B C j ha hB hC).descent hGRH ha hb hB hC

end Chowla.Terminal

