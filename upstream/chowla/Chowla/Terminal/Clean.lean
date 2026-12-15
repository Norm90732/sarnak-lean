module

public import Chowla.Terminal.Linked
public import Chowla.Terminal.Incidence
public import Chowla.Forbidden.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Excluding a deficient projection on every retained edge -/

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

open Filter Finset Levels Ladder MarkedGraph Forbidden

variable {D : Scene} {k l n A : ℕ} {ι : Type*}
    {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G}
    {a b B C : ℝ} {j : ℕ}

/-- A deficient projection produces an approximation in a previously
excluded cofactor window. The diameter, height, and denominators of the
approximation all fit in the same enlarged budget. -/
theorem links_of_safe [Fintype ι] (h₀ : 0 < D.h) (hr : 0 ≤ log (rate D.x l))
    (hgeom : G.model.GeometryComplexityLE (log (rate D.x l)))
    (hcent : Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1)
    (h₁ : (log (rate D.x l)+2)^30 ≤ log (rate D.x k))
    (h₂ : (log (rate D.x l)+A)^A ≤ log (rate D.x k))
    (hc : AlignedBound s A)
    (hgraph : Graph E z f D.U D.X D.h D.Q (1 / rate D.x n))
    (hs : Safe E z T s D.h (rate D.x k) D.Q)
    (h : Comparisons D G z T E l) :
    Links D G z T E l := by
  intro i j p q he
  obtain ⟨t,hi,hi',hj,hj',K,g,hK,hE,hsplit,ha,hb⟩ := h he
  rcases pair_alternatives G hcent hr hgeom hK hE with
    ⟨o,χ,hχ,hhor,hχ',ho⟩ | hg
  · exfalso
    have hm : χ ∈ forms G.model.basis ⌊rate D.x k⌋₊ := by
      rw [← exp_log (rate_pos ..),mem_forms_exp]
      exact ⟨hχ,hhor,fun j => (hχ' j).trans h₁⟩


    have hB : exp ((log (rate D.x l)+A)^A) ≤ rate D.x k :=
      (exp_le_exp.mpr h₂).trans_eq (exp_log (rate_pos ..))
    obtain ⟨hp,hq⟩ := hgraph.positions.labels he
    have hq₀ := hgraph.positions.qpos
    cases o
    · have hv := hc (G:=G) (i:=false) hr hgeom.1 hq₀
        (hgraph.positions.band q hq).1 h₀ hi hi' hhor hχ' ho hsplit ha
      exact (hs he χ hm).1 (Approx.mono hv hB)
    · have hv := hc (G:=G) (i:=true) hr hgeom.1 hq₀
        (hgraph.positions.band p hp).1 h₀ hj hj' hhor hχ' ho hsplit hb
      exact (hs he χ hm).2 (Approx.mono hv hB)
  · exact ⟨t,hi,hi',hj,hj',K,g,hsplit,ha,hb,hg⟩

/-- Exponent at which the forbidden-label argument must be applied,
given the input edge density and the log-height exponent. -/
def reserve (n l A : ℕ) : ℕ := max (n+1) (max ((l+1)*30) ((l+1)*A))

theorem reserve_ge (n l A : ℕ) : n+1 ≤ reserve n l A := le_max_left .. 


theorem reserve_bounds (n l A : ℕ) :
    ∀ᶠ x : ℝ in atTop,
      (log (rate x l)+2)^30 ≤ log (rate x (reserve n l A)) ∧
      (log (rate x l)+A)^A ≤ log (rate x (reserve n l A)) := by
  filter_upwards [rate_comp l 30,rate_comp l A,tendsto_log_R.eventually_ge_atTop 1,
    R_tendsto.eventually_ge_atTop 1] with x ht hu hv hw
  have hr := log_nonneg (rate_ge_one hw l)
  constructor
  · have hx : 0 ≤ log (rate x l)+2 := by linarith
    have hh : (log (rate x l)+2)^30 ≤ (log (rate x l)+(↑(30:ℕ):ℝ))^30 :=
      pow_le_pow_left₀ hx (by norm_num) _
    exact (hh.trans ht).trans (log_le_log (rate_pos ..) (rate_mono hv
      ((le_max_left ..).trans (le_max_right ..))))
  · exact hu.trans (log_le_log (rate_pos ..) (rate_mono hv
      ((le_max_right ..).trans (le_max_right ..))))

/-- The vertex set, orbit at each vertex, and the associated test are
unchanged in the second alternative. Only some edges are removed. -/
theorem clean (hb : 0 < b) (s d n l A : ℕ) (hc : AlignedBound s A) :
    let k := reserve n l A
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {ι : Type*} [Fintype ι]
      {E : Lift.Edges ι} {z : ι → ℕ} {f : ι → Word} {T : ι → Nil G},
      G.model.GeometryComplexityLE (log (rate D.x l)) →
      Module.finrank ℚ (LieAlgebra.center ℚ G.L) = 1 →
      Graph E z f D.U D.X D.h D.Q (1 / rate D.x n) → Comparisons D G z T E l →
      Obstructed D G z T s (k+1) ∨
        ∃ E' : Lift.Edges ι, Graph E' z f D.U D.X D.h D.Q (1 / rate D.x (k+1)) ∧
          Links D G z T E' l := by


  intro k
  have hn : n+1 ≤ k := reserve_ge ..
  have hk : 1 ≤ k := by omega
  filter_upwards [window, log_rad_tendsto.eventually_ge_atTop 1,
    large_x.eventually (reserve_bounds n l A), eventually_native hb s d k s hk]
    with D hw hx hbounds hsel
  intro G ι _ E z f T hg hcent hgraph hcomp
  have hr := rate_mono hx (show n ≤ k by omega)
  have h₁ := graph_mono hgraph (one_div_le_one_div_of_le (rate_pos ..) hr)
  rcases hsel T h₁ with ⟨χ,hχ,hhor,hχ',V,hv,hV⟩ | ⟨E',hsub,hG,hSafe⟩
  · have hR := rate_mono hx (Nat.le_succ k)
    exact Or.inl ⟨χ,hχ,hhor,fun i => (hχ' i).trans (log_le_log (rate_pos ..) hR),
      V,hv,fun i hi => (hV i hi).mono hR⟩
  · exact Or.inr ⟨E',hG,links_of_safe hw.1.h_pos
      (log_nonneg (rate_ge_one hw.1.scale l)) hg hcent hbounds.1 hbounds.2 hc
      hG hSafe (hcomp.sub hsub)⟩

end Chowla.Terminal

