module

public import Chowla.Lift.Last
public import Chowla.Lift.Packing
public import Chowla.PrimeTwist.Labels

/-! # The two mixing inputs on the terminal lifted graph -/

@[expose] public section

namespace Chowla.Lift

open Finset Filter ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

variable {α : Type*} {E : Edges α} {P : Finset ℕ}
  {Y Q D : ℝ} {X : α → ℝ} {d : ℕ}

def residueError (N : ℕ) : ℝ := discrepancyConst * 2 * (N : ℝ)^(-(2:ℝ)/3)

def residueCost (d : ℕ) : ℝ := 2 * arithmeticConst * rootLoss d

def locationError (D : ℝ) (N : ℕ) : ℝ :=
  2 * (discrepancyConst * (4 * (2 * D + 1) + 1) * (N : ℝ)^(-(2:ℝ)/3))

def locationCost : ℝ := 4 * arithmeticConst

theorem residueCost_pos (hd : 0 < d) : 0 < residueCost d := by
  have := arithmeticConst_pos
  unfold residueCost rootLoss
  positivity

theorem locationCost_pos : 0 < locationCost :=
  mul_pos (by norm_num) arithmeticConst_pos

theorem Positions.configuration (h : Positions E X P Y Q) (S : Finset α) :
    Configuration S X Y 2 := by
  refine ⟨?_,h.unit_bound S⟩
  intro x _
  constructor <;> linarith [(h.scale x).1,(h.scale x).2,h.hY]

theorem Positions.located (h : Positions E X (dyadicPrimes Q) Y Q)
    (S : Finset α) (F : Edges α) (hF : ∀ x ∈ S, ∀ y ∈ S, F x y ⊆ E x y) :
    Located S S F X X Q 1 := by
  intro x hx y hy p q hpq
  have h' := hF x hx y hy hpq
  exact ⟨(h.labels h').1,(h.labels h').2,(h.loc h').trans (by linarith [h.hQ])⟩

def reverse (E : Edges α) : Edges α := fun x y => (E x y).image Prod.swap

@[simp] theorem mem_reverse {x y : α} {p q : ℕ} :
    (p,q) ∈ reverse E x y ↔ (q,p) ∈ E x y := by
  simp [reverse, Prod.ext_iff, and_comm]

theorem reverse_card (E : Edges α) (x y : α) : (reverse E x y).card = (E x y).card :=
  card_image_of_injective _ Prod.swap_injective

theorem eventually_twisted (hGRH : DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (d : ℕ), 0 < d →
      TwistedMix E V (dyadicPrimes Q) d (Y ^ C)
        (residueError (dyadicPrimes Q).card) (residueCost d) := by
  filter_upwards [eventually_self_mixing hGRH C hC] with Y hmix
  intro Q hQ hQY hN α E X h V d hd b hb hR S _ f F hf hF
  let : NeZero b := ⟨hb.ne'⟩
  have hc : Compatible S S F f f d := by
    intro i hi j hj p q hpq
    obtain ⟨_,hp,hq,he⟩ := hF i hi j hj hpq
    exact ⟨(ZMod.isUnit_iff_coprime _ _).mpr hp,(ZMod.isUnit_iff_coprime _ _).mpr hq,he⟩
  have hl := h.located S F (by
    rintro x hx y hy ⟨p,q⟩ hpq
    exact (hF _ hx _ hy hpq).1)
  have H := hmix Q 1 2 hQ hQY (inv_le_one_of_one_le₀ h.hY) le_rfl b hR d hd S X f F
    (h.configuration S) hf hl hc
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  unfold residueError residueCost
  have hY := h.ypos
  have hroot : 0 ≤ rootLoss d := by unfold rootLoss; positivity
  have ha := arithmeticConst_pos
  calc
    _ ≤ discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * S.card +
        arithmeticConst * (rootLoss d / Real.sqrt b) * (1 * (2*Y) * S.card / Y) := by
      gcongr
      exact h.card_bound S
    _ = _ := by field_simp

theorem eventually_spatial (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      0 < (dyadicPrimes Q).card → ∀ {α : Type*} (E : Edges α) (X : α → ℝ),
      Positions E X (dyadicPrimes Q) Y Q → ∀ (V : Finset α) (D : ℝ), 0 ≤ D →
      SpatialMix E V X (dyadicPrimes Q) Y Q D
        (locationError D (dyadicPrimes Q).card) locationCost := by
  filter_upwards [eventually_location_self hGRH] with Y hmix
  intro Q hQ hQY hN α E X h V D hD S _ v s hs hs' hv hloc
  let M := 4 * (2 * D + 1) + 1
  have hc : Configuration S v Y M :=
    ⟨fun x hx => ⟨(hv x hx).1,(hv x hx).2.1⟩,
      h.inverse_unit_bound S hD (fun x hx => (hv x hx).2.2)⟩
  have hl : Located S S (reverse E) v v Q s := by
    intro i hi j hj p q hpq
    have he := mem_reverse.mp hpq
    exact ⟨(h.labels he).2,(h.labels he).1,hloc i hi j hj he⟩
  have H := hmix Q s M hQ hQY hs hs' S v (reverse E) hc hl
  simp only [reverse_card] at H
  apply (div_le_iff₀ (by positivity : (0:ℝ) < ((dyadicPrimes Q).card:ℝ)^2)).mp
  apply H.trans
  have hY := h.ypos
  have hs0 := (inv_pos.mpr hY).trans_le hs
  have hM : 0 < M := by unfold M; positivity
  have ha := arithmeticConst_pos
  have hd := discrepancyConst_pos
  calc
    _ ≤ discrepancyConst * M * ((dyadicPrimes Q).card : ℝ)^(-(2:ℝ)/3) * (2*Y) +
        arithmeticConst * (s * (2*Y) * (2*Y) / Y) := by
      gcongr <;> exact h.card_bound S
    _ = _ := by unfold locationError locationCost M; field_simp; ring

end
end Chowla.Lift
