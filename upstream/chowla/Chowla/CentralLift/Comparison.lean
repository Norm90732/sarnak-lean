module

public import Chowla.CentralLift.Basic

/-! # Many common neighbours and the exceptional-label bound -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι) {C : ℝ} {u v : Pt α} {p : ℕ}

def branches (C : ℝ) (u v : Pt α) := F.P.filter fun a => ∃ c, F.Branch C u v a c

/-- If descent fails, distinct dilations have disjoint sets of colours. -/
theorem branch_cap (hs : F.Small C) (h : ¬F.D (F.grow C) u v) :
    (F.branches C u v).card ≤ F.J := by
  let f (a : ℕ) := if h : ∃ c, F.Branch C u v a c then h.choose else (0 : Hor ι)
  have hf (a) (ha : a ∈ F.branches C u v) : F.Branch C u v a (f a) := by
    have hh := (mem_filter.mp ha).2
    unfold f
    rw [dite_eq_left hh]
    exact hh.choose_spec
  apply le_trans _ (F.color_cap hs u v)
  refine card_le_card_of_injOn f (fun a ha => F.colors hs (hf a ha)) ?_
  intro a ha b hb he
  by_contra hne
  have he' := hf a ha
  rw [he] at he'
  exact h (F.descend hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne he' (hf b hb))

/-- More than J times the local occupancy gives a descended comparison. -/
theorem common (hs : F.Small C) (hu : u.2 ∈ F.P) (hv : v.2 ∈ F.P)
    {S : Finset (Pt α)} (hsize : F.occupancy < S.card)
    (hp : ∀ a ∈ S, a.2 ∈ F.P) (ha : ∀ a ∈ S, F.D C u a) (hb : ∀ a ∈ S, F.D C v a) :
    F.D (F.grow C) u v := by
  by_contra hbad
  have hmap (a : Pt α) (h : a ∈ S) : a.2 ∈ F.branches C u v := by
    obtain ⟨c,A,hA⟩ := ha a h
    obtain ⟨e,B,hB⟩ := hb a h
    exact mem_filter.mpr ⟨hp _ h,_,F.two hs hu hv (hp _ h) hA hB⟩
  have hl := F.pos.thin_loc S (F.loc u) hp (fun a h => F.D_loc (F.symm (ha a h)))
  apply hsize.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width C)
    (fun r _ => hl r)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul (F.branch_cap hs hbad) (width_mono hs)

theorem between [DecidableEq α] {S T : Finset (Pt α)} (hs : F.Small C)
    (hS : F.Cluster C S) (hT : F.Cluster C T) (h : F.occupancy < (S ∩ T).card)
    (hu : u ∈ S) (hv : v ∈ T) : F.D (F.grow C) u v :=
  F.common hs (hS.1 _ hu) (hT.1 _ hv) h
    (fun a ha => hS.1 a (mem_inter.mp ha).1)
    (fun a ha => hS.2 _ hu a (mem_inter.mp ha).1)
    (fun a ha => hT.2 _ hv a (mem_inter.mp ha).2)

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans (F.D_loc hxu)
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.pos.band d hd).2 hz (abs_nonneg _) (by have := F.pos.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc Frame.loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.pos.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.pos.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      add_le_add (add_le_add (hscaled p hp a (F.D_loc hxy)) (hscaled _ hu b (F.D_loc hxu)))
        (hscaled _ hv c (F.D_loc hyv))
    _ = _ := by ring

lemma corner_branch (hs : F.Small C) (h : F.Corner C p u v) :
    p ∈ F.branches C u v := by
  obtain ⟨hp,hu,hv,q,hq,x,y,⟨c,D,hD⟩,⟨e,A,hA⟩,⟨f,B,hB⟩⟩ := h
  exact mem_filter.mpr ⟨hp,_,F.three hs hp hq hu hv hD hA hB⟩

end Chowla.CentralLift.System
