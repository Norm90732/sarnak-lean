module

public import Chowla.Abelian.Selection
public import Chowla.Abelian.Local
public import Chowla.Abelian.Rates
public import Chowla.MarkedGraph.Abelian
public import Chowla.Terminal.Twist

/-! # Combining the scalar graph comparison with the twist estimate

The order used for the eventual estimates is fixed before the scene is
chosen. The graph and the whole collection of tests can then depend on
that scene.
-/

@[expose] public section
noncomputable section
open Filter Finset
open scoped Classical

namespace Chowla.Terminal

open Lift.Poly (LipschitzTheorem)

variable {a b B C : ℝ}

/-- The terminal obstruction for a polynomial phase on every retained
block, assuming the comparison theorem for the increased degree. -/
theorem abelian_of_comparison
    (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C)
    (j d k : ℕ) (hcomp : LipschitzTheorem.{0} (d+1) 1) :
    ∀ᶠ D in scenes a b B C j, ¬ D.Many (rate D.x k)
      (fun u f => ∃ P, Abelian.Test d D.h u (rate D.x k) P f) := by
  obtain ⟨A,L,t,hA,ht,hcomp⟩ := hcomp
  obtain ⟨K,_,hselect⟩ := Abelian.common.{0} (d+1)
  let r := k+1+2
  let s := max (r+1) (d+1+2)
  have hb' : 0 < b := by linarith
  have hroom := Abelian.room_eventually (a := a) (B := B) (C := C) (j := j)
    hb' ht hA (by unfold r; omega : 0 < r) (d+1) K L
  filter_upwards [hroom,abelian_graph ha hb hB hC j (d+1) (k+1) r (by omega) (by omega),
    log_rad_tendsto.eventually_ge_atTop 1,logY_power_Q 1000000 (by simpa using hb),
    Q_power 3,(Y_tendsto hb').eventually hcomp,
    archimedean hGRH ha (by linarith : 100 ≤ b) s] with D H hg hr hlog hq hc har
  intro hmany
  let T := rate D.x r
  let R := T^K
  have h₁ := rate_mono hr (show k ≤ k+1 by omega)
  have h₂ : rate D.x (k+1) ≤ T := rate_mono hr (by unfold r;omega)
  have hnew : D.Many (rate D.x (k+1))
      (fun u f => ∃ P, Abelian.Test (d+1) D.h u T P f) := by
    apply hmany.transfer h₁
    rintro u f hl ⟨P,hp⟩
    exact ⟨f,⟨P,hp.degree.trans (Nat.le_succ _),(hp.mono (h₁.trans h₂)).data⟩,hl.mono h₁⟩
  obtain ⟨V,f,E,hf,hv,hcnt,he⟩ := hnew.graphical hg
  have : Nonempty V := by
    have hc' : 0 < V.card := by
      by_contra! hm
      rw [Nat.eq_zero_of_le_zero hm,Nat.cast_zero,mul_zero] at hcnt
      exact H.scale.ypos.not_ge hcnt
    exact (card_pos.mp hc').to_subtype
  choose P hP using fun i => (hf i).1
  obtain ⟨F,b₀,hpos,hbal,hden,hb₀,hb₀',hco⟩ :=
    hselect H.scale H.two H.enough he hP
  have hb₀'' : (b₀:ℝ) ≤ 1/(1/R)^1 := by
    rw [pow_one,one_div,one_div,inv_inv]
    exact hb₀'
  have hden' := H.density
  have hpr := hpos
  rw [D.dyadic] at hpr hden hden'
  have hsmall : 1/R ≤ 1 := by
    rw [one_div]
    exact inv_le_one_of_one_le₀ H.one
  have hsync := hc D.Q hlog hq (f := P) (h := (100*D.h:ℝ)) (δ := 1/R) (E₀ := R)
    (b₀ := b₀) hpr hbal H.one H.long hden' hsmall hden hb₀ hb₀''
    (fun i => (hP i).degree) hco
  rw [← D.dyadic] at hsync
  exact Abelian.synchronized_impossible H.scale har H.card hv hP
    (fun i => (hf i).2.mono h₂) hpos (by linarith [H.two]) H.loss H.one
    H.freq H.saving hsync

end Chowla.Terminal

