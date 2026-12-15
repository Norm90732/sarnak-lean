module

public import Chowla.Lift.Kernel

/-! # Returning the stable-kernel iteration to the labelled graphs -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Y Q C ε t d b B e σ β : ℝ} {U W : Finset α} {V : ℕ → Finset α}
  {P : Finset ℕ} {X : α → ℝ} {E : Edges α}

/-- The geometric or frequency data can depend on the actual retained labels.
The hypothesis is one lift on an admissible graph with the current data.
The resulting data must persist on subgraphs. -/
theorem Stable.iterate_labelled
    (h : Stable (1/Y) C ε t d b B σ β (kernel Y P E) U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G → ∀ R,
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤ e * (Y * (P.card : ℝ)^2) ∧
        F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧ ∃ R,
      State (1/Y) d b (n * e) (kernel Y P E) (kernel Y P G) R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) := by
  let L := fun j (T : α → α → ℝ) (_ : Finset α) =>
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F j G ∧ T = kernel Y P G
  have hL : L 0 (kernel Y P E) ∅ := ⟨E,le_rfl,hsym,h₀,rfl⟩
  have hY := hpos.ypos
  suffices ∃ T R, L n T R ∧ State (1/Y) d b (n * e) (kernel Y P E) T R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧ Design (1/Y) T (U \ R) (W \ R)
        (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) by
    obtain ⟨T,R,⟨G,hg,hgs,hfg,rfl⟩,st,hcost,hd⟩ := this
    exact ⟨G,hg,hgs,hfg,R,st,hcost,hd⟩
  apply h.iterate L hL n he hn
  intro j hj T R hT hd
  obtain ⟨G,hg,hgs,hfg,rfl⟩ := hT
  obtain ⟨H,hh,hhs,hl,hr⟩ := lift j hj G hg hgs hfg R hd
  have hHE := hh.trans hg
  refine ⟨kernel Y P H,(hpos.sub hHE).bounds hhs hP,kernel_mono hY.le hh P, ?_, ?_⟩
  · rw [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ (by positivity)]
    exact hl
  · intro S _
    refine ⟨induced H (univ \ S),(induced_le _ _).trans hHE,hhs.induced _,
      hsub hr (induced_le _ _),?_⟩
    rw [kernel_induced]
    rfl

end Chowla.Paths
