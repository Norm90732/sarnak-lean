module

public import Chowla.Bipartition.Inverse
public import Chowla.Bipartition.Selection

/-! # From directed identifications to one symmetric graph -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum

variable {α γ ι : Type*} {E : Edges α} {x : α → ℝ} {P : Finset ℕ}
  {Y Q h K K' : ℝ} {i l : α} {p q d : ℕ}

/-- Either orientation is allowed to center its smooth estimate at the
first endpoint. An enlargement by a factor two contains both windows. -/
theorem nearby (hs : Positions E x P Y Q) (hh : 0 < h)
    (he : (p,q) ∈ E i l) :
    |h*x i/q - h*x l/p| ≤ h/Q := by
  obtain ⟨hp,hq⟩ := hs.labels he
  have h₁ := hs.qpos
  have h₂ := (hs.band _ hp).1
  have h₃ := (hs.band _ hq).1
  have hp' := h₁.trans_le h₂
  have hq' := h₁.trans_le h₃
  have hloc := hs.loc he
  rw [show h*x i/q - h*x l/p = h * (p*x i - q*x l) / (p*q) by field_simp,
    abs_div,abs_mul,abs_of_pos hh,abs_of_pos (mul_pos hp' hq')]
  rw [div_le_div_iff₀ (by positivity) h₁,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) h₃ h₁.le hp'.le) hh.le

variable [Fintype ι]

/-- Information supplied by one directed edge. The two vertex maps are
evaluated at opposite sides of the cut. -/
def DirectedEdge (B : Bracket ι) (d b : ℕ)
    (v : Bool → α → ℕ → ι → ℝ) (z : Bool → α → ℕ → ℝ) (x : α → ℝ)
    (Q h K : ℝ) (i l : α) (p q : ℕ) : Prop :=
  ∃ c D, Nonempty (RawEdge B d b (v false i) (v true l) (z false i) (z true l)
    p q c D K (h*x i/q) (h/Q))

variable [Fintype α] {C : Finset γ} {B : Bracket ι} {b : γ → ℕ}
  {v : γ → Bool → α → ℕ → ι → ℝ} {z : γ → Bool → α → ℕ → ℝ}

/-- An entire vertex family after the change of coordinates on the
right side of the directed cut. No consistency of the initial color
choices in opposite directions is required. -/
theorem selectRaw (hs : Positions E x P Y Q) (hb : Balanced E)
    (ho : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → i ≠ l)
    (hc : 0 < countEdges E univ univ) (hh : 0 < h) (hK : 0 ≤ K)
    (h₁ : K ≤ K') (h₂ : reverseCost d K ≤ K')
    (he : ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∃ a ∈ C,
      DirectedEdge B d (b a) (v a) (z a) x Q h K i l p q) :
    ∃ a ∈ C, ∃ σ : α → Bool, ∃ F : Edges α, F ≤ E ∧ Balanced F ∧
      countEdges E univ univ ≤ 2*C.card * countEdges F univ univ ∧
      Raw B d (b a) F x (fun i => v a (σ i) i) (fun i => z a (σ i) i) Q h K' := by
  let R (a : γ) := DirectedEdge B d (b a) (v a) (z a) x Q h K
  obtain ⟨a,ha,σ,F,hF,hb',hn,hr⟩ := directed hc hb ho R he
  refine ⟨a,ha,σ,F,hF,hb',hn,?_⟩
  intro i l p q hw
  rcases hr hw with ⟨hi,hl,c,D,⟨e⟩⟩|⟨hl,hi,c,D,⟨e⟩⟩
  · simp only [hi,hl]
    exact ⟨c,D,⟨e.weaken h₁⟩⟩
  · simp only [hi,hl]
    have hm := nearby hs hh (hF i l hw)
    exact ⟨-c,-D,⟨e.inverse hK (div_pos hh hs.qpos) hm h₂⟩⟩

end Chowla.Bipartition
