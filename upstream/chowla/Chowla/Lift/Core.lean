module

public import Chowla.Lift.Transport
public import Chowla.Lift.Denominator
public import Mathlib.Order.Interval.Finset.Nat

/-! # A single denominator and a common residual on many edges -/

@[expose] public section

namespace Chowla.Lift

open Finset
noncomputable section
variable {α : Type*} {d : ℕ} {Y Q ε τ B t : ℝ} {X ρ : α → ℝ}
  {a : α → ℚ} {E : Edges α} {P : Finset ℕ} {V U : Finset α}

theorem popular_denominator (a : α → ℚ) (S : Finset α) (hS : S.Nonempty)
    (hB : ∀ x ∈ S, ((a x).den : ℝ) ≤ B) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ B ∧ (S.card : ℝ) ≤
      B * ((S.filter fun x => (a x).den = b).card : ℝ) := by
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun x => (a x).den) hS
  let D := Icc 1 (a x).den
  let f := fun x => (a x).den
  have hmap : Set.MapsTo f (S : Set α) (D : Set ℕ) :=
    fun y hy => mem_Icc.mpr ⟨(a y).den_pos,hmax y hy⟩
  obtain ⟨b,hb,hm⟩ := exists_max_image D (fun k => (S.filter fun y => f y = k).card)
    ⟨f x,hmap hx⟩
  have hcard : D.card = (a x).den := by simp [D, Nat.card_Icc]
  have hcount : S.card ≤ D.card * (S.filter fun y => f y = b).card := by
    rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hm
  rw [hcard] at hcount
  refine ⟨b,(mem_Icc.mp hb).1,(Nat.cast_le.mpr (mem_Icc.mp hb).2).trans (hB _ hx),?_⟩
  exact (Nat.cast_le.mpr hcount).trans (by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hB _ hx) (by positivity))

theorem abs_propagate {f : α → ℝ} {u : ℝ} {r : ℕ → ℝ} {x y : α} {i : ℕ}
    (hp : Propagates E V f u r) (he : Link E V x y)
    (hx : |f x - u| ≤ r i) : |f y - u| ≤ r (i+1) := by
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  have h3 := hp he 1 (by norm_num) i (by simpa using h2)
  have h4 := hp he (-1) (by norm_num) i (by linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- An induced subgraph with many labelled edges, one denominator and one
residual center. The fifth step includes the neighbors of the selected vertices. -/
theorem common_core [DecidableEq α]
    (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε)
    (ha : ExactEdges E V a d) (hB : ∀ x ∈ V, ((a x).den : ℝ) ≤ B)
    (hb0 : 0 < B) (hbq : B < Q) (ht : 0 < t) (hτ : 0 < τ)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card)
    (hdeg : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card) :
    ∃ (u : ℝ) (b : ℕ) (T : Finset α), 0 < b ∧ (b : ℝ) ≤ B ∧ T ⊆ V ∧
      (∀ x ∈ T, (a x).den = b ∧
        |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) ∧
      (t^2/B) * Y * (P.card : ℝ)^2 ≤ countEdges E T T := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε / Q^d := by positivity
  obtain ⟨u,hcount⟩ := hreach.concentrate (h.propagates hρ hε)
    (fun u => radius_nonneg hY hD d u 0) hτ (by linarith [mul_pos ht hY])
  let S := U.filter fun x => |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 4
  have hS : t * Y ≤ (S.card : ℝ) := (by linarith : t*Y ≤ (U.card : ℝ) - 2*τ).trans hcount
  have hsV : S ⊆ V := (filter_subset _ _).trans hu
  have hs0 : S.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos ht hY).trans_le hS)
  obtain ⟨b,hb1,hb2,hb⟩ := popular_denominator a S hs0 (fun x hx => hB x (hsV hx))
  let R := S.filter fun x => (a x).den = b
  let T := V.filter fun x => (a x).den = b ∧
    |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5
  have hR : t*Y/B ≤ (R.card : ℝ) := (div_le_iff₀' hb0).mpr (hS.trans hb)
  have hrT : R ⊆ T := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hsV hx,hb,(mem_filter.mp hx).2.trans
      (radius_mono hY hD _ _ (show 4 ≤ 5 by decide))⟩
  have hrow : ∀ x ∈ R, row E V x ⊆ row E T x := by
    intro x hx
    obtain ⟨hx,hb⟩ := mem_filter.mp hx
    rintro ⟨y,p,q⟩ hy
    obtain ⟨hy,he⟩ := mem_row.mp hy
    have hden := ha.equal_den h.labelling (fun p hp => (h.band p hp).1)
      (fun z hz => (hB z hz).trans_lt hbq) (hsV hx) hy he
    have hl : Link E V x y := ⟨hsV hx,hy,⟨(p,q),he⟩⟩
    exact mem_row.mpr ⟨mem_filter.mpr ⟨hy,hden.symm.trans hb,
      abs_propagate (h.propagates hρ hε u) hl (mem_filter.mp hx).2⟩,he⟩
  refine ⟨u,b,T,hb1,hb2,filter_subset _ _,fun _ hx => (mem_filter.mp hx).2,?_⟩
  calc
    _ = (t*Y/B) * (t * (P.card : ℝ)^2) := by ring
    _ ≤ R.card * (t * (P.card : ℝ)^2) :=
      mul_le_mul_of_nonneg_right hR (by positivity)
    _ ≤ countEdges E T T := by
      rw [count_rows, ← nsmul_eq_mul, ← sum_const]
      exact (sum_le_sum (s := R) (g := fun x => ((row E T x).card : ℝ)) fun x hx =>
        (hdeg x (hsV (mem_filter.mp hx).1)).trans (Nat.cast_le.mpr
          (card_le_card (hrow x hx)))).trans
          (sum_le_sum_of_subset_of_nonneg hrT (fun _ _ _ => by positivity))

end
end Chowla.Lift
