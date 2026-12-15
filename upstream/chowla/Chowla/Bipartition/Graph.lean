module

public import Chowla.Bipartition.Raw
public import Chowla.MarkedGraph.Graph

/-! # Retaining the graph bounds under a common rational identification -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph

variable {α γ ι : Type*} [Fintype α] {E F : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ T : ℝ}

theorem retain (g : Graph E z f U X h Q δ) (he : 0 ≤ δ) (ht : 1 ≤ T)
    (hs : F ≤ E) (hbal : Balanced F)
    (hm : countEdges E univ univ ≤ T * countEdges F univ univ) :
    Graph F z f U X h Q (δ/T) := by
  have hp := zero_lt_one.trans_le ht
  refine ⟨g.positions.sub hs,hbal,?_,fun i l _ _ e => g.off (hs i l e),?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ T]
    exact g.dense.trans hm
  intro i l p q e
  have hq := g.positions.qpos
  exact (mul_le_mul_of_nonneg_right (div_le_self he ht)
    (show 0 ≤ MarkedGraph.width h Q by unfold MarkedGraph.width; positivity)).trans (g.large (hs i l e))

variable [Fintype ι] {B : Bracket ι} {C : Finset γ} {b : γ → ℕ}
    {H K K' : ℝ} {d : ℕ} {v : γ → Bool → α → ℕ → ι → ℝ}
    {w : γ → Bool → α → ℕ → ℝ}

/-- The graph keeps the original physical overlaps and a symmetric
family of two-step comparisons in the transformed coordinates. -/
theorem selectGraph (g : Graph E z f U X h Q δ) (he : 0 < δ) (hU : 0 < U.card)
    (ht : 1 ≤ T) (ht' : 2*(C.card:ℝ) ≤ T)
    (hh : 0 < H) (hK : 0 ≤ K) (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (hedge : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (w a) (fun i => position h (z i)) Q H K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (δ/T) ∧
      Raw B d (b a) D (fun i => position h (z i))
        (fun i => v a (σ i) i) (fun i => w a (σ i) i) Q H K' := by
  have hy := g.positions.ypos
  have hc : 0 < countEdges E univ univ := lt_of_lt_of_le (by positivity) g.dense
  obtain ⟨a,ha,σ,D,hs,hb,hc,hr⟩ := selectRaw g.positions g.balanced
    (fun _ _ _ _ e => (g.off e).1) hc hh hK h₁ h₂ hedge
  have hd : 0 ≤ countEdges D univ univ := by unfold countEdges; positivity
  exact ⟨a,ha,σ,D,hs,retain g he.le ht hs hb
    (hc.trans (mul_le_mul_of_nonneg_right ht' hd)),hr⟩

end Chowla.Bipartition
