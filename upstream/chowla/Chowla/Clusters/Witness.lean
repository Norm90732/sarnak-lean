module

public import Chowla.Clusters.Square
public import Chowla.Lift.Graph

/-! # Witnesses to failure of movement along an edge

Rows are (input vertex, output vertex, carried prime label). The two
counts are defined on the larger set of all geometrically allowed
arcs, independently of the chosen subgraph.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters

abbrev Arc (α : Type*) := α × State α
abbrev Row (α : Type*) := α × α × ℕ

namespace Frame

variable {α : Type*} (F : Frame α) {C : ℝ}
variable {p q r s : ℕ} {x y x' y' : α}

def Failed (C : ℝ) (p q : ℕ) (a b : Row α) : Prop :=
  F.D C (a.1,p) (a.2.1,q) ∧ F.D C (b.1,p) (b.2.1,q) ∧
  F.D C (a.1,a.2.2) (b.1,b.2.2) ∧ ¬F.D (F.grow C) (a.2.1,a.2.2) (b.2.1,b.2.2)

lemma failed_corner (hp : p ∈ F.P) (hq : q ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (h : F.Failed C p q (x,y,r) (x',y',s)) : F.Corner C p (y,r) (y',s) :=
  ⟨hp,hr,hs,q,hq,x,x',h.1,h.2.1,h.2.2.1⟩

variable [Fintype α]

def rows := (univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P

def allowed (C : ℝ) :=
  ((univ : Finset α) ×ˢ (univ : Finset α) ×ˢ F.P ×ˢ F.P).filter
    fun e => F.D C (e.1,e.2.2.1) (e.2.1,e.2.2.2)

@[simp] theorem mem_rows : (x,y,r) ∈ F.rows ↔ r ∈ F.P := by simp [rows]

@[simp] theorem mem_allowed : (x,y,p,q) ∈ F.allowed C ↔
    p ∈ F.P ∧ q ∈ F.P ∧ F.D C (x,p) (y,q) := by simp [allowed, and_assoc]

def first (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α) :=
  F.rows.filter fun a => F.Failed C e.2.2.1 e.2.2.2 (e.1,e.2.1,r) a

def second (C : ℝ) (r : ℕ) (e : Arc α) : Finset (Row α × Row α) :=
  (F.rows ×ˢ F.rows).filter fun z =>
    F.D C (e.1,r) (z.1.1,z.1.2.2) ∧ F.Failed C e.2.2.1 e.2.2.2 z.1 z.2

@[simp] theorem mem_first : (x',y',s) ∈ F.first C r (x,y,p,q) ↔
    s ∈ F.P ∧ F.Failed C p q (x,y,r) (x',y',s) := by simp [first]

@[simp] theorem mem_second {x₁ y₁ x₂ y₂ : α} {s₁ s₂ : ℕ} :
    ((x₁,y₁,s₁),(x₂,y₂,s₂)) ∈ F.second C r (x,y,p,q) ↔
    s₁ ∈ F.P ∧ s₂ ∈ F.P ∧ F.D C (x,r) (x₁,s₁) ∧
      F.Failed C p q (x₁,y₁,s₁) (x₂,y₂,s₂) := by simp [second, and_assoc]

variable [DecidableEq α]

omit [Fintype α] in
/-- Restriction to two successive location windows bounds a fibre, even
when the second window depends on the first vertex. -/
lemma fibre_pair {ι : Type*} (S : Finset ι) (f g : ι → α)
    (a : ℝ) (b : α → ℝ) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hf : ∀ z ∈ S, |(p : ℝ)*F.X (f z) - a| ≤ C*F.Q)
    (hg : ∀ z ∈ S, |(q : ℝ)*F.X (g z) - b (f z)| ≤ C*F.Q)
    (hinj : ∀ z ∈ S, ∀ z' ∈ S, f z = f z' → g z = g z' → z = z') :
    S.card ≤ (width C)^2 := by
  have hfirst : (S.image f).card ≤ width C := by
    refine F.card_loc _ hp a ?_
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    exact hf z hz
  rw [sq]
  apply le_trans _ (Nat.mul_le_mul_left _ hfirst)
  apply card_le_mul_card_image_of_maps_to (f := f) (fun _ hz => mem_image_of_mem f hz)
  intro x _
  let T := S.filter fun z => f z = x
  have hi : Set.InjOn g (T : Set ι) := by
    intro z hz z' hz' he
    obtain ⟨h₁,e₁⟩ := mem_filter.mp hz
    obtain ⟨h₂,e₂⟩ := mem_filter.mp hz'
    exact hinj z h₁ z' h₂ (e₁.trans e₂.symm) he
  rw [← card_image_of_injOn hi]
  apply F.card_loc _ hq (b x)
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  exact he ▸ hg z hz

/-- Total count of incident witnesses is a sum over the first coordinate. -/
def incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :=
  (F.allowed C).biUnion fun e => {e} ×ˢ W e

@[simp] lemma mem_incidence {ι : Type*} [DecidableEq ι] {W : Arc α → Finset ι}
    {e : Arc α} {a : ι} : (e,a) ∈ F.incidence C W ↔ e ∈ F.allowed C ∧ a ∈ W e := by
  simp [incidence]

lemma card_incidence {ι : Type*} [DecidableEq ι] (C : ℝ) (W : Arc α → Finset ι) :
    (F.incidence C W).card = ∑ e ∈ F.allowed C, (W e).card := by
  rw [incidence, card_biUnion]
  · simp
  · intro e _ e' _ hne
    refine disjoint_left.mpr ?_
    intro z hz hz'
    exact hne ((mem_singleton.mp (mem_product.mp hz).1).symm.trans
      (mem_singleton.mp (mem_product.mp hz').1))

end Frame
end Chowla.Clusters
