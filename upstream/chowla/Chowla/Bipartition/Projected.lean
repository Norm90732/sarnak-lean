module

public import Chowla.Bipartition.Symmetric
public import Chowla.Bipartition.Budget
public import Chowla.Bipartition.Enlarge
public import Chowla.MarkedGraph.Density

/-! # A symmetric graph from the projected edge identities -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Levels Direct MarkedGraph OAI.Erdos3 Real Ladder Bipartition

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

def projectionIndex (k l : ℕ) := max k ((l+1)*120) + 1

/-- The two additional rate increases are independent of the number
of vertices, the graph density exponent and the prime ranges. -/
structure ProjectionSpace (x : ℝ) (s d k l : ℕ) : Prop where
  room : Bipartition.Room x d (2*s) (projectionIndex k l)
  large : 2 ≤ log (R x)
  rank : (d:ℝ) ≤ log (rate x l)
  step : (s:ℝ) ≤ log (rate x l)
  cost : (log (rate x l)+2)^120 ≤ log (rate x (projectionIndex k l))
  smooth : dilationCost (2*s)*exp ((log (rate x l)+2)^120) ≤ rate x (projectionIndex k l)

variable {s d k l : ℕ} {x : ℝ}

theorem projection_space (s d k : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ x : ℝ in atTop, ProjectionSpace x s d k l := by
  let J := max k ((l+1)*120)
  have hj : 0 < J := lt_of_lt_of_le (by positivity) (le_max_right ..)
  have ht := Real.tendsto_log_atTop.comp (rate_atTop l hl)
  filter_upwards [eventually_room d (2*s) (show 0 < J+1 by omega),
    tendsto_log_R.eventually_ge_atTop 2,ht.eventually_ge_atTop d,ht.eventually_ge_atTop s,
    rate_comp l 120,(rate_atTop J hj).eventually_ge_atTop (dilationCost (2*s))]
    with x hu h₁ h₂ h₃ h₄ h₅
  change (d:ℝ) ≤ log (rate x l) at h₂
  change (s:ℝ) ≤ log (rate x l) at h₃
  have hr : 1 ≤ log (R x) := by linarith
  have hp : 0 ≤ log (rate x l) := (Nat.cast_nonneg _).trans h₂
  have he : (log (rate x l)+2)^120 ≤ log (rate x J) := by
    refine le_trans ?_ (h₄.trans (Real.log_le_log (rate_pos ..)
      (rate_mono hr (le_max_right ..))))
    exact pow_le_pow_left₀ (by positivity) (by norm_num) 120
  refine ⟨hu,h₁,h₂,h₃,he.trans (Real.log_le_log (rate_pos ..)
    (rate_mono hr (Nat.le_succ J))),?_⟩
  have hq := (Real.exp_le_exp.mpr he).trans_eq (Real.exp_log (rate_pos ..))
  exact (mul_le_mul h₅ hq (exp_pos _).le (rate_pos ..).le).trans
    (by rw [← sq]; exact rate_nat_pow (by simpa using h₁) (by linarith) J)

variable {D : Scene} {G : Geometry s d} {α : Type*} [Fintype α]
    {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G}

theorem ProjectionSpace.combine (h : ProjectionSpace D.x s d k l)
    (F : Subdirect.Frame G.L d)
    (hg : Graph E z f D.U D.X D.h D.Q (1/rate D.x k)) (hU : 0 < D.U.card)
    (hh : 0 < D.h)
    (he : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      Projected F D.h (z i) p q (T i) (T n) D.Q (log (rate D.x l))) :
    Symmetric D G z f T E F (projectionCost k l) := by
  let r := log (rate D.x l)
  let J := projectionIndex k l
  let t := rate D.x J
  let vx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    horiz F (if u then φ else .refl) (T i)
  let zx (φ : G.L ≃ₗ⁅ℚ⁆ G.L) (u : Bool) (i : α) :=
    vertical F (if u then φ else .refl) (T i)
  have hr : 0 ≤ r := (Nat.cast_nonneg _).trans h.rank
  have h₁ : (r+2)^8 ≤ log t :=
    (pow_le_pow_right₀ (by linarith) (by decide : 8 ≤ 120)).trans h.cost
  have h₂ : ∀ ⦃i n p q⦄, (p,q) ∈ E i n →
      ∃ φ b, (φ,b) ∈ palette G.model.basis (log t) ∧
        DirectedEdge F.bracket (2*s) b (vx φ) (zx φ) (fun i => position D.h (z i))
          D.Q (100*(D.h:ℝ)) t i n p q := by
    intro i n p q hpq
    obtain ⟨φ,hφ,hψ,b,hb,hb',c,W,⟨e⟩⟩ := he hpq
    have hmem : (φ,b) ∈ palette G.model.basis (log t) :=
      mem_palette.mpr ⟨⟨fun i j => (hφ i j).trans h₁,fun i j => (hψ i j).trans h₁⟩,hb,
        hb'.trans (exp_le_exp.mpr h.cost)⟩
    exact ⟨φ,b,hmem,c,W,⟨widen (h := D.h) (u := z i) (Q := (D.Q:ℝ)) e hh hg.positions.qpos (exp_pos _).le h.smooth⟩⟩
  have hm : rate D.x k ≤ t := rate_mono (by linarith [h.large])
    ((le_max_left _ _).trans (Nat.le_succ _))
  have hg' := graph_mono hg (one_div_le_one_div_of_le (rate_pos _ _) hm)
  obtain ⟨φ,b,hb,σ,E',hs,hg'',hr'⟩ :=
    h.room.select (v := vx) (w := zx) G.model.basis le_rfl hg' hU
      (by positivity : 0 < 100*(D.h:ℝ)) h₂
  obtain ⟨⟨hφ,hψ⟩,hb,hb'⟩ := mem_palette.mp hb
  have hu : t ≤ rate D.x (projectionCost k l) :=
    rate_mono (by linarith [h.large]) (Nat.le_succ J)
  have hl := log_le_log (rate_pos ..) hu
  refine ⟨φ,fun i j => (hφ i j).trans hl,fun i j => (hψ i j).trans hl,b,hb,
    hb'.trans ((exp_log (rate_pos ..)).le.trans hu),σ,E',hs,hg'',?_⟩
  intro i n p q pq
  exact hr' pq

/-- Projection of a single linked edge, before the color is fixed. -/
def LocalProjection (s d : ℕ) : Prop :=
  ∀ {h u v p q : ℕ} {G : Geometry s d} {A T : Nil G} {Q r : ℝ},
  Linked G h u v p q A T (MarkedGraph.width h Q) r →
  ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis r →
  0 < h → 0 < Q → Q ≤ q → 2 ≤ s → (s:ℝ) ≤ r → (d:ℝ) ≤ r →
  Projected F h u p q A T Q r

theorem projected_of_local {a b B C : ℝ} {j : ℕ} (s d k l : ℕ)
    (hs : 2 ≤ s) (hl : 1 ≤ l) (hlocal : LocalProjection s d) :
    ∀ᶠ D in scenes a b B C j, ∀ {G : Geometry s d} {α : Type*} [Fintype α]
      {E : Lift.Edges α} {z : α → ℕ} {f : α → Word} {T : α → Nil G},
      ∀ F : Subdirect.Frame G.L d, F.Bounds G.model.basis (log (rate D.x l)) →
      Graph E z f D.U D.X D.h D.Q (1/rate D.x k) → Links D G z T E l →
      0 < D.U.card → Symmetric D G z f T E F (projectionCost k l) := by
  filter_upwards [window,large_x.eventually (projection_space s d k hl)] with D hw h
  intro G α _ E z f T F hF hg he hU
  have hh : 0 < D.h :=
    (pow_pos (zero_lt_two.trans_le hw.1.posQ) _).trans_le hw.1.length
  refine h.combine F hg hU hh ?_
  intro i n p q pq
  exact hlocal (he pq) F hF hh hg.positions.qpos
    (hg.positions.band q (hg.positions.labels pq).2).1 hs h.step h.rank

/-- Subsequent rate enlargements preserve both sides of the comparison. -/
theorem Symmetric.mono {F : Subdirect.Frame G.L d}
    (h : Symmetric D G z f T E F k) (ht : rate D.x k ≤ rate D.x l) :
    Symmetric D G z f T E F l := by
  obtain ⟨φ,h₁,h₂,b,hb,hb',σ,E',hs,hg,hr⟩ := h
  have hl := log_le_log (rate_pos ..) ht
  refine ⟨φ,fun i j => (h₁ i j).trans hl,fun i j => (h₂ i j).trans hl,b,hb,hb'.trans ht,
    σ,E',hs,graph_mono hg (one_div_le_one_div_of_le (rate_pos ..) ht),?_⟩
  intro i n p q he
  obtain ⟨c,W,⟨e⟩⟩ := hr he
  exact ⟨c,W,⟨e.weaken ht⟩⟩

end Chowla.Terminal
