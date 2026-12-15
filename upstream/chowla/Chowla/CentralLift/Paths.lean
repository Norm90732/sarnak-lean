module

public import Chowla.CentralLift.Reach

/-! # The marked comparison rule and the branch identities

The path relation records only nonconstant central coefficients. Right
horizontal factors are constant, so their alternating products contribute
only to degree zero. Paths have at most three comparisons, each scaled by
one additional prime. The uniqueness hypothesis concerns a single direct
comparison and a path on exactly the same two inputs.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift

/-- Marked horizontal uniqueness, in the form used for one lift.
Path n x y a b A compares g_x(at) to g_y(bt) through n links. -/
structure Marked {α ι : Type*} (F : System α ι) where
  bad : α → Finset ℕ
  Path : ℕ → α → α → ℕ → ℕ → Coeff → Prop
  one : ∀ ⦃x y p q r c A⦄, p ∈ F.P → q ∈ F.P → r ∈ F.P →
    F.Comp F.limit (x,p) (y,q) c A → Path 1 x y (q*r) (p*r) (shift r A)
  append : ∀ ⦃n x y z a b d A B⦄, n ≤ 2 → Path n x y a b A → Path 1 y z b d B →
    Path (n+1) x z a d (A+B)
  unique : ∀ ⦃n x y p q b A B⦄, n ≤ 3 → p ∈ F.P → q ∈ F.P →
    p ∉ bad x → q ∉ bad x → Path 1 x y (p*q) b A → Path n x y (p*q) b B →
    ∀ i : ℕ, 0 < i → i ≤ F.pos.d → A i = B i

namespace Marked

variable {α ι : Type*} {F : System α ι} (M : Marked F)
    {p q r s k : ℕ} {x y x' y' : α} {A B D L : Coeff} {a b c e : Hor ι}

/-- Triangle comparison. Repeated r=s is allowed and gives consistency
between different members with a common label. -/
lemma triangle (hk : k ∈ F.P) (hr : r ∈ F.P) (hs : s ∈ F.P)
    (hxr : r ∉ M.bad x) (hxs : s ∉ M.bad x)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (x,k) (y',s) b B)
    (hL : F.Comp F.limit (x',r) (y',s) e L) :
    Level F.pos.d k (shift r B - shift s A) := by
  have h₁ := M.one hk hr hs hA
  have h₂ := M.one hr hs hk hL
  rw [Nat.mul_comm s k,Nat.mul_comm r k] at h₂
  have hthree := M.append (by decide : 1 ≤ 2) h₁ h₂
  have hd := M.one hk hs hr hB
  rw [Nat.mul_comm s r] at hd
  intro i hi hdi
  have h := M.unique (by decide : 1+1 ≤ 3) hr hs hxr hxs hd hthree i hi hdi
  rw [Pi.sub_apply,h,Pi.add_apply,add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The direct edge and the route via two matching branches. -/
lemma square (hk : k ∈ F.P) (hr : r ∈ F.P) (hp : p ∈ F.P) (hq : q ∈ F.P)
    (hxq : q ∉ M.bad x) (hxr : r ∉ M.bad x)
    (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Comp F.limit (x,k) (x',r) a A)
    (hB : F.Comp F.limit (y,k) (y',r) b B)
    (hL : F.Comp F.limit (x',p) (y',q) e L) :
    Level F.pos.d k (shift r D - shift q A + shift p B) := by
  have hd := M.one hp hq hr hD
  have h₁ := M.one hk hr hq hA
  have h₂ := M.one hp hq hk hL
  have h₃ := M.one hr hk hp (F.reverse hB)
  rw [Nat.mul_comm r q] at h₁
  rw [Nat.mul_comm q k] at h₂
  rw [Nat.mul_comm k p,Nat.mul_comm r p] at h₃
  have hpath := M.append (by decide : 1 + 1 ≤ 2) (M.append (by decide : 1 ≤ 2) h₁ h₂) h₃
  intro i hi hdi
  have h := M.unique (by decide : 1+1+1 ≤ 3) hq hr hxq hxr hd hpath i hi hdi
  rw [Pi.add_apply,Pi.sub_apply,h]
  refine ⟨L i, ?_⟩
  simp only [Pi.add_apply,shift,Pi.neg_apply]
  ring

end Marked
end Chowla.CentralLift
