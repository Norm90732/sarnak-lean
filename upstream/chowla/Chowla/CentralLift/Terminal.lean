module

public import Chowla.CentralLift.Iterate
public import Chowla.Lift.PrimeScale

/-! # A terminal graph with a large central modulus

All retained edges satisfy the corrected congruence, with rich
collision-free walks available at every retained vertex.
-/

@[expose] public section
noncomputable section
open Filter Finset Chowla.Lift Chowla.Paths Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype α] [DecidableEq α] {F : Geometry α ι}
  {E G : Edges α} {U W Z : Finset α} {V : ℕ → Finset α} {Y d : ℝ}

/-- Consequences needed for rational splitting and the last graph comparison. -/
structure Terminal (F : Geometry α ι) (Y d : ℝ) (E G : Edges α) (Z : Finset α)
    (m : ℕ) (τ : α → Coeff) : Prop where
  sub : G ≤ E
  symm : Balanced G
  labels : Positions G F.pos.X F.pos.P Y F.pos.Q
  support : ∀ ⦃x y p q⦄, (p,q) ∈ G x y → x ∈ Z ∧ y ∈ Z
  graph : ∃ U W V, Paths.Ready Y F.pos.P G d (seed d F.J₀) U W V ∧ Z = V 4
  mass : (sideSize d)^2 * (Y * F.pos.N^2) ≤ countEdges G univ univ
  degree : ∀ x ∈ Z, floorSize d F.J₀ * F.pos.N^2 ≤ (row G Z x).card
  walks : ∀ x ∈ Z, Lift.capacity (length Y F.pos.P.card) F.pos.P.card ≤ (row G Z x).card
  small : Z.card < F.pos.P.card ^ length Y F.pos.P.card
  large : F.pos.Q^(rounds Y) ≤ m
  correction : F.Corrects G m τ

theorem terminate {S : Separation F} (h : Fits S) (hd : 0 < d) (hd' : d ≤ 1)
    (he : F.Respects E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q) (hsym : Balanced E)
    (hs : Scale Y F.pos.Q F.pos.P.card)
    (hn : (rounds Y:ℝ)*stageLoss F.pos.N ≤ totalLoss F.pos.N)
    (hp : Params F.pos.N d F.J₀)
    (hprep : Prepared Y F.pos.P E d (seed d F.J₀) U W V) :
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  obtain ⟨G,hG,hb,⟨m,τ,hm,hτ⟩,U',W',V',hr⟩ :=
    iterate h hd hd' he hpos hsym _ hn hp hprep
  have hP : 0 < F.pos.P.card := Nat.cast_pos.mp hs.npos
  have hy := hpos.ypos
  have hdeg := design_minimum hy hP hr.design
  refine ⟨G,V' 4,m,τ,hG,hb,hpos.sub hG,?_,⟨U',W',V',hr,rfl⟩,?_,hdeg,
    (fun x hx => hs.degree hp.2.2 (hdeg x hx)),hs.walk_size _ (hpos.card_bound _),hm,hτ⟩
  · intro x y p q hx
    exact hr.design.support x y ((kernel_pos hy hP).mpr ⟨_,hx⟩)
  have hm := hr.design.edge_mass
  rw [kernel_edges hy, le_div_iff₀ (by positivity)] at hm
  exact hm

open ErdosGRH
universe u v

/-- Uniformly in the initial palette, the whole lift uses only the fixed
analytic band, density and polynomial-size margins. -/
theorem eventually_terminal (hGRH : DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ (α : Type u) (ι : Type v) [Fintype α] [DecidableEq α] [Nonempty α]
      (F : Geometry α ι) (S : Separation F) (E : Edges α) (d : ℝ),
    F.pos.P = dyadicPrimes F.pos.Q → Real.log Y ^ 1000000 ≤ F.pos.Q → F.pos.Q ^ 3 ≤ Y →
    Fits S → 0 < d → d ≤ 1 → (1+F.J₀)*d ≤ 1 → F.pos.N^(-densityGap) ≤ 8*d →
    F.Respects E → Positions E F.pos.X F.pos.P Y F.pos.Q → Balanced E →
    8*d*(Fintype.card α : ℝ)*F.pos.N^2 ≤ countEdges E univ univ →
    ∃ G Z m τ, Terminal F Y d E G Z m τ := by
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [Paths.eventually_ready.{u} hGRH cut_pos hg, eventually_scale hGRH,
    eventually_counts hGRH eventually_params] with Y hprep hscale hparams
  intro α ι inst dec ne F S E d hpr hlo hup hfit hd hd' hj hl he hpos hsym hdens
  have hs := hscale F.pos.Q hlo hup
  have hp := hparams F.pos.Q hlo hup
  have hr := hprep F.pos.Q hlo hup
  rw [← hpr] at hs hp
  dsimp only at hr
  rw [← hpr] at hr
  obtain ⟨hP,hn,h₀⟩ := hr
  obtain ⟨U,W,V,hV⟩ := h₀ hpos hsym hd hd' (Nat.cast_nonneg F.J₀) hj hl hdens
  exact terminate hfit hd hd' he hpos hsym hs hn
    (hp d F.J₀ hd hd' (Nat.cast_nonneg F.J₀) hj hl) hV

end Chowla.CentralLift
