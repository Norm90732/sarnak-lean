module

public import Chowla.CentralLift.Geometry
public import Chowla.PrimeTwist.Bracket

/-! # Two-step multiplication in the comparison coordinates -/

@[expose] public section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift
variable {ι : Type*}

def vec (c : Hor ι) : ι → ℝ := fun i => c i

@[simp] lemma vec_add (a b : Hor ι) : vec (a+b) = vec a + vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_sub (a b : Hor ι) : vec (a-b) = vec a - vec b := by
  funext i
  simp [vec]

@[simp] lemma vec_neg (a : Hor ι) : vec (-a) = -vec a := by
  funext i
  simp [vec]

variable [Fintype ι]
variable {B : Bracket ι} {a b c : Hor ι} {x y z e f : ι → ℝ} {u v w A D g j : ℝ}

def lattice (B : Bracket ι) (a b : Hor ι) : ℤ := ∑ j, (∑ i, B.M i j * a i) * b j

lemma lattice_real (B : Bracket ι) (a b : Hor ι) :
    (lattice B a b:ℝ) = B.apply (vec a) (vec b) := by
  simp [lattice,vec,Bracket.apply]

lemma negL (B : Bracket ι) (x y : ι → ℝ) : B.apply (-x) y = - B.apply x y := by
  simpa using B.smul_left (-1) x y

lemma negR (B : Bracket ι) (x y : ι → ℝ) : B.apply x (-y) = - B.apply x y := by
  simpa using B.smul_right (-1) x y

lemma subL (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply (x-y) z = B.apply x z - B.apply y z := by
  simp only [sub_eq_add_neg,B.add_left,negL]

lemma subR (B : Bracket ι) (x y z : ι → ℝ) :
    B.apply x (y-z) = B.apply x y - B.apply x z := by
  simp only [sub_eq_add_neg,B.add_right,negR]

/-- The equality (x,u) = (e,g)(y,v)(a,A) pointwise. -/
structure Match (B : Bracket ι) (x y : ι → ℝ) (u v : ℝ) (a : Hor ι) (A : ℝ)
    (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : x = e + y + vec a
  central : u-v = A + g + B.apply e y + B.apply (e+y) (vec a)

namespace Match

lemma reverse (h : Match B x y u v a A e g) : Match B y x v u (-a) (-A) (-e) (-g) := by
  constructor
  · rw [h.horiz,vec_neg]
    abel
  rw [h.horiz, vec_neg]
  simp only [B.add_left,B.add_right,negL,negR,B.self]
  have hh := h.central
  rw [B.add_left] at hh
  linarith

lemma chain (h : Match B x y u v a A e g) (k : Match B y z v w b D f j) :
    Match B x z u w (a+b) (A+D+lattice B b a) (e+f) (g+j+B.apply e f) := by
  constructor
  · rw [h.horiz,k.horiz,vec_add]
    abel
  have hh := h.central
  have hk := k.central
  rw [k.horiz] at hh
  simp only [lattice_real,vec_add,B.add_left,B.add_right] at hh hk ⊢
  linarith

lemma same (h : Match B x y u v a A e g) (k : Match B x y u v a D f j) :
    e = f ∧ A-D = j-g := by
  have he := add_right_cancel (add_right_cancel (h.horiz.symm.trans k.horiz))
  subst f
  exact ⟨rfl,by linarith [h.central,k.central]⟩

/-- The horizontal discrepancy enters through the commutator evaluated
at the source. Its remaining terms have bounded size or are integral. -/
lemma difference (h : Match B x y u v a A e g) (k : Match B x y u v b D f j) :
    2 * B.apply x (vec (a-b)) + (A-D+lattice B a b) = j-g+B.apply e f := by
  have hf : f = e + vec a - vec b := by
    have hxy := h.horiz.symm.trans k.horiz
    calc
      f = (f + y + vec b) - y - vec b := by abel
      _ = _ := by rw [← hxy]; abel
  have hh := h.central
  have hk := k.central
  rw [hf] at hk
  rw [h.horiz,hf]
  simp only [lattice_real,vec_sub,B.add_left,B.add_right,subL,subR,B.self] at hh hk ⊢
  rw [B.flip (vec a) y,B.flip (vec b) y] at hk
  linarith

end Match
end Chowla.CentralLift
