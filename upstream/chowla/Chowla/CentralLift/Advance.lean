module

public import Chowla.CentralLift.Solve

/-! # A single central lift on the surviving vertices

Each vertex receives one integer polynomial. The conclusion holds on
every retained arc with the original comparison constants.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : System α ι}
variable {C σ θ : ℝ} {E E' Es Ew : Edges α} {V W S : Finset α} {r : ℕ}

theorem System.Ready.base_le (h : F.Ready C σ θ) : F.base ≤ F.limit := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg 11)
  have h₁ := F.le_outer hc
  exact ((h.radius _).trans h₁).trans ((F.le_grow (hc.trans h₁)).trans h.hsmall)

def Lifted (F : System α ι) (E' : Edges α) (r : ℕ) (τ : α → Coeff) : Prop :=
  (∀ x, Degree F.pos.d (τ x)) ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E' x y →
    ∀ ⦃c A⦄, F.Comp F.base (x,p) (y,q) c A →
      Level F.pos.d r (A + shift q (τ x) - shift p (τ y))

namespace Marked
variable [Fintype α] [DecidableEq α] (M : Marked F)

/-- At least one matched label avoids the two forbidden sets. -/
def Room : Prop := ∀ x y : α,
  ((1 + (M.bad x).card + (M.bad y).card : ℝ) * width F.limit) < F.N^((995:ℝ)/1000)

theorem complete (h : F.Ready C σ θ) (he : F.Respects E) (hr : r ∈ F.P)
    (hroom : M.Room) (hg : F.Gate E Ew V r F.weak (F.radii C 10))
    (hw : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  let U (x : α) := F.through (F.radii C 11) F.threshold (x,r)
  have hu x hx := F.last_union h (hreg x hx) (hreach x hx)
  obtain ⟨τ,hτ,hsol⟩ := M.joint_solution (S := U) hr W (fun x hx => (hu x hx).2.1)
  refine ⟨τ,hτ,?_⟩
  intro x y p q hxy c A hA
  obtain ⟨hx,hy,hE⟩ := hsub hxy
  obtain ⟨S₁,S₂,hS₁,hS₂,hx',hy',hm₁,hm₂,hmatch⟩ :=
    F.matched_last h he hg (hw hx) (hw hy) hE (hreach x hx)
  have h₁ := (hu x hx).2.2 S₁ hS₁ hx' hm₁
  have h₂ := (hu y hy).2.2 S₂ hS₂ hy' hm₂
  have hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < S₂.card := by
    exact_mod_cast (hroom x y).trans_le ((h.lower le_rfl le_rfl).trans hm₂)
  have hxy' := (hg.choose_spec.2 (hw hx) (hw hy) hE).1
  refine M.along_edge he h.base_le hr (hmark hxy) hxy' (F.extend hA h.base_le)
    (hu x hx).2.1 (hu y hy).2.1 (hu x hx).1 (hu y hy).1 (hsol x hx) (hsol y hy)
    h₂ hbig ?_
  intro v hv
  obtain ⟨a,ha,hv'⟩ := hmatch v hv
  exact ⟨a,h₁ ha,hv'⟩

theorem advance {Ts Tw : α → α → ℝ} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hroom : M.Room)
    (hgs : ∀ i < 4, F.Gate E Es V r θ (F.radii C i))
    (hgw : ∀ i < 7, F.Gate E Ew V r F.weak (F.radii C (4+i)))
    (hs : ∀ ⦃x y⦄, 0 < Ts x y → Link Es V x y)
    (hw : ∀ ⦃x y⦄, 0 < Tw x y → Link Ew V x y)
    (hstart : ∀ x ∈ S, F.reached r C (σ*F.N) x)
    (hW : W ⊆ V) (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hpath : ∀ x ∈ W, ∃ y, Paths.Reaches Ts S 4 y ∧ Paths.Reaches Tw {y} 6 x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y)
    (hmark : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → q ∉ M.bad x) :
    ∃ τ : α → Coeff, Lifted F E' r τ := by
  have hreach (x) (hx : x ∈ W) := F.propagate h he hgs (fun i hi => hgw i (by omega))
    hs hw hstart (hpath x hx)
  exact M.complete h he hr hroom (hgw 6 (by decide)) hW hreg hreach hsub hmark

end Marked
end Chowla.CentralLift
