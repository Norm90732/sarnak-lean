module

public import Chowla.CentralLift.Congruence
public import Chowla.Clusters.Uniform

/-! # Local comparison data for a central lift

The scalar frame supplies positions and the prime band. The additional
relation records an integral horizontal constant and central coefficients
in the variable Mt. A branch is a composed path with one extra dilation.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

abbrev Hor (ι : Type*) := ι → ℤ

structure System (α ι : Type*) where
  pos : Frame α
  base : ℝ
  limit : ℝ
  grow : ℝ → ℝ
  base_ge : 1/10 ≤ base
  grows : ∀ ⦃C⦄, 0 ≤ C → C ≤ grow C
  monotone : Monotone grow
  Comp : ℝ → Pt α → Pt α → Hor ι → Coeff → Prop
  degree : ∀ ⦃C u v c D⦄, Comp C u v c D → Degree pos.d D
  location : ∀ ⦃C u v c D⦄, Comp C u v c D → |pos.loc u - pos.loc v| ≤ C*pos.Q
  extend : ∀ ⦃C R u v c D⦄, Comp C u v c D → C ≤ R → Comp R u v c D
  reverse : ∀ ⦃C u v c D⦄, Comp C u v c D → Comp C v u (-c) (-D)
  Branch : ℝ → Pt α → Pt α → ℕ → Hor ι → Prop
  palette : ℝ → Pt α → Pt α → Finset (Hor ι)
  J : ℕ
  J₀ : ℕ
  colors : ∀ ⦃C u v a c⦄, C ≤ limit → Branch C u v a c → c ∈ palette C u v
  color_cap : ∀ ⦃C⦄, C ≤ limit → ∀ u v, (palette C u v).card ≤ J
  initial_cap : ∀ u v, (palette base u v).card ≤ J₀
  two : ∀ ⦃C⦄ ⦃u v a : Pt α⦄ ⦃c e D B⦄, C ≤ limit →
    u.2 ∈ pos.P → v.2 ∈ pos.P → a.2 ∈ pos.P →
    Comp C u a c D → Comp C v a e B → Branch C u v a.2 (c-e)
  three : ∀ ⦃C x x' y y' p q r s c e f D B A⦄, C ≤ limit →
    p ∈ pos.P → q ∈ pos.P → r ∈ pos.P → s ∈ pos.P →
    Comp C (x,p) (y,q) c D → Comp C (x',p) (y',q) e B →
    Comp C (x,r) (x',s) f A → Branch C (y,r) (y',s) p (f-c+e)
  descend : ∀ ⦃C u v a b c⦄, C ≤ limit → a ∈ pos.P → b ∈ pos.P → a ≠ b →
    Branch C u v a c → Branch C u v b c → ∃ e D, Comp (grow C) u v e D

namespace System

variable {α ι : Type*} (G : System α ι) {C R : ℝ} {u v : Pt α}

abbrev P := G.pos.P
abbrev Q := G.pos.Q
abbrev X := G.pos.X
abbrev N := G.pos.N
abbrev loc := G.pos.loc
abbrev weak := G.pos.weak
abbrev cutoff := G.pos.cutoff
abbrev threshold := G.pos.threshold
abbrev Small (C : ℝ) := C ≤ G.limit
abbrev outer (C : ℝ) := G.grow (G.grow C)
abbrev initial := G.grow G.base
abbrev occupancy := G.J * width G.limit

def D (C : ℝ) (u v : Pt α) : Prop := ∃ c A, G.Comp C u v c A

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ G.P) ∧ ∀ u ∈ S, ∀ v ∈ S, G.D C u v

def Respects (E : Edges α) : Prop :=
  G.pos.Respects E ∧ ∀ ⦃x y p q⦄, (p,q) ∈ E x y → G.D G.base (x,p) (y,q)

lemma labelling {E : Edges α} (h : G.Respects E) : Labelling E G.P := G.pos.labelling h.1

lemma D_loc (h : G.D C u v) : |G.loc u - G.loc v| ≤ C*G.Q := by
  obtain ⟨_,_,h⟩ := h
  exact G.location h

lemma symm (h : G.D C u v) : G.D C v u := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.reverse h⟩

lemma D_mono (h : G.D C u v) (hle : C ≤ R) : G.D R u v := by
  obtain ⟨_,_,h⟩ := h
  exact ⟨_,_,G.extend h hle⟩

lemma cluster_mono {S T : Finset (Pt α)} (h : G.Cluster C S) (ht : T ⊆ S) :
    G.Cluster C T := ⟨fun z hz => h.1 z (ht hz),fun _ hu _ hv => h.2 _ (ht hu) _ (ht hv)⟩

lemma thin_cluster {S : Finset (Pt α)} (hc : G.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact G.pos.thin_loc S (G.loc z) hc.1 fun u hu => G.D_loc (hc.2 u hu z hz)

lemma le_grow (hC : 0 ≤ C) : C ≤ G.grow C := G.grows hC
lemma grow_nonneg (hC : 0 ≤ C) : 0 ≤ G.grow C := hC.trans (G.grows hC)
lemma le_outer (hC : 0 ≤ C) : C ≤ G.outer C := (G.grows hC).trans (G.grows (G.grow_nonneg hC))
lemma outer_mono (h : C ≤ R) : G.outer C ≤ G.outer R := G.monotone (G.monotone h)
lemma small_mono (h : C ≤ R) (hs : G.Small R) : G.Small C := h.trans hs

variable [Fintype α]
abbrev pool := G.pos.pool
abbrev window := G.pos.window

end System
end Chowla.CentralLift
