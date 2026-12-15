module

public import Chowla.CentralLift.Normal

/-! # Uniformity of path uniqueness in the level and the correction -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Geometry α ι}

def Geometry.system (F : Geometry α ι) (m : ℕ) (τ : α → Coeff) : System α ι where
  pos := F.pos
  base := F.base
  limit := F.limit
  grow := F.grow
  base_ge := F.base_ge
  grows := F.grows
  monotone := F.monotone
  Comp := F.At m τ
  degree := fun {_ _ _ _ _} h => h.choose_spec.2.1
  location := fun {_ _ _ _ _} h => F.location h.choose_spec.1
  extend := by
    rintro _ _ _ _ _ _ ⟨D,hD,h⟩ hle
    exact ⟨D,F.extend hD hle,h⟩
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := F.Via m τ
  palette := F.palette
  J := F.J
  J₀ := F.J₀
  colors := fun {_ _ _ _ _} hC h => F.colors hC h.choose_spec.1
  color_cap := F.color_cap
  initial_cap := F.initial_cap
  two := fun {_ _ _ _ _ _ _ _} hC hu hv hw h k => Geometry.At.two hC hu hv hw h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} hC hp hq hr hs h k l => Geometry.At.three hC hp hq hr hs h k l
  descend := fun {_ _ _ _ _ _} hC ha hb hne h k => Geometry.Via.descend hC ha hb hne h k

namespace Separation
variable (S : Separation F) {m : ℕ} {τ : α → Coeff}

/-- The physical coordinates are recovered by adding the two endpoint
corrections. At internal vertices these cancel exactly. -/
def Route (m : ℕ) (τ : α → Coeff) (n : ℕ) (x y : α) (a b : ℕ) (B : Coeff) : Prop :=
  ∃ A, S.Path n x y a b A ∧ ∀ i, 0 < i → i ≤ F.pos.d →
    (A + shift a (τ x) - shift b (τ y)) i = (m:ℤ)^i * B i

lemma one_route {x y : α} {p q r : ℕ} {c : Hor ι} {B : Coeff}
    (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P) (hr : r ∈ F.pos.P)
    (h : F.At m τ F.limit (x,p) (y,q) c B) :
    S.Route m τ 1 x y (q*r) (p*r) (shift r B) := by
  obtain ⟨A,hA,hB⟩ := h
  refine ⟨_,S.one hp hq hr hA,?_⟩
  intro i hi hd
  have he := hB.2 i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,shift,Nat.cast_mul,mul_pow] at he ⊢
  linear_combination (r:ℤ)^i * he

lemma append_route {n a b d : ℕ} {x y z : α} {A B : Coeff} (hn : n ≤ 2)
    (h : S.Route m τ n x y a b A) (k : S.Route m τ 1 y z b d B) :
    S.Route m τ (n+1) x z a d (A+B) := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  refine ⟨_,S.append hn hD hL,?_⟩
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

lemma unique_route {n p q b : ℕ} {x y : α} {A B : Coeff}
    (hm : 0 < m) (hn : n ≤ 3) (hp : p ∈ F.pos.P) (hq : q ∈ F.pos.P)
    (hxp : p ∉ S.bad x) (hxq : q ∉ S.bad x)
    (h : S.Route m τ 1 x y (p*q) b A) (k : S.Route m τ n x y (p*q) b B) :
    ∀ i, 0 < i → i ≤ F.pos.d → A i = B i := by
  obtain ⟨D,hD,hA⟩ := h
  obtain ⟨L,hL,hB⟩ := k
  intro i hi hd
  have h₁ := hA i hi hd
  have h₂ := hB i hi hd
  simp only [Pi.sub_apply,Pi.add_apply,S.unique hn hp hq hxp hxq hD hL i hi hd] at h₁
  exact mul_left_cancel₀ (show (m:ℤ)^i ≠ 0 by positivity) (h₁.symm.trans h₂)

/-- The same forbidden sets serve at all levels. -/
def marks (m : ℕ) (hm : 0 < m) (τ : α → Coeff) : Marked (F.system m τ) where
  bad := S.bad
  Path := S.Route m τ
  one := fun {_ _ _ _ _ _ _} hp hq hr h => S.one_route hp hq hr h
  append := fun {_ _ _ _ _ _ _ _ _} hn h k => S.append_route hn h k
  unique := fun {_ _ _ _ _ _ _ _} hn hp hq hxp hxq h k => S.unique_route hm hn hp hq hxp hxq h k

end Separation
end Chowla.CentralLift
