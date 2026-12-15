module

public import Chowla.Paths.PrimeSetup
public import Chowla.Paths.Labelled
public import Chowla.Paths.Choices
public import Chowla.Paths.Spread

/-! # Iterating the lifted graph at the arithmetic scales

This module joins the dyadic-prime comparison, the four-step path theorem,
the two choices of endpoint cutoff, and the labelled pruning iteration.
The single-lift hypothesis is left in a form shared by both applications.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace Chowla.Paths
open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : Finset ℕ} {Y Q d σ c a : ℝ} {X : α → ℝ} {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α}

/-- The uniform interface for one geometric step and for the terminal graph. -/
structure Ready (Y : ℝ) (P : Finset ℕ) (E : Edges α) (d σ : ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design (1/Y) (kernel Y P E) U W V (side arithmeticConst d / 2)
    (floorDeg arithmeticConst d σ / 2) σ (beta arithmeticConst d σ / 2)
  majorant : Majorant (1/Y) arithmeticConst (spectralError P.card) (kernel Y P E)

/-- The retained kernel is induced on the original labelled graph, so all
external deletions can be specified by actual subcollections of labels. -/
theorem Prepared.iterate (h : Prepared Y P E d σ U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (hn : n * stageLoss P.card ≤ totalLoss P.card)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G →
      ∀ U' W' V', Ready Y P G d σ U' W' V' →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧
      ∃ U' W' V', Ready Y P G d σ U' W' V' := by
  unfold Prepared at h
  have hle := induced_le E (V 4)
  have hs : 0 ≤ stageLoss P.card := by unfold stageLoss; positivity
  have hl (j : ℕ) (hj : j < n) (G : Edges α) (hg : G ≤ induced E (V 4))
      (hgs : Balanced G) (hfg : F j G) (R : Finset α)
      (hD : Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
          (side arithmeticConst d / 2) (floorDeg arithmeticConst d σ / 2)
          σ (beta arithmeticConst d σ / 2)) :
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H :=
    lift j hj G (hg.trans hle) hgs hfg _ _ _
      ⟨hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩
  obtain ⟨G,hg,hgs,hfg,R,_,_,hD⟩ := h.iterate_labelled
    (hpos.sub hle) (hsym.induced _) hP F (hsub h₀ hle) hsub n hs hn hl
  exact ⟨G,hg.trans hle,hgs,hfg,_,_,_,hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩

/-- Given an ordinary labelled graph of density at least 8d, supply all
estimates needed for the adaptive lifting iteration. J = 0 is allowed.
The displayed scale gap controls the allowed density exponent. -/
theorem eventually_ready (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < c) (ha : a * 512 < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {X : ι → ℝ} {E : Edges ι} {d J : ℝ},
      Positions E X P Y Q → Balanced E → 0 < d → d ≤ 1 →
      0 ≤ J → (1 + J) * d ≤ 1 → (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card ι : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d (testCut arithmeticConst c d J) U W V := by
  obtain ⟨A,hA,hcut⟩ := testCut_range arithmeticConst_pos hc
  have ha' : a * ((48 + 16 * 29 : ℕ) : ℝ) < 1/40000 := by norm_num; exact ha
  filter_upwards [eventually_prepare_primes hGRH hA 29 ha'] with Y hy
  intro Q hlo hup
  obtain ⟨hp,hl,h⟩ := hy Q hlo hup
  refine ⟨hp,hl,?_⟩
  intro ι inst dec ne X E d J hpos hsym hd hd1 hj hj1
  exact h hpos hsym (hcut d J hd hd1 hj hj1)

end Chowla.Paths
