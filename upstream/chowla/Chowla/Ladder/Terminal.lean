module

public import Chowla.Ladder.Apply
public import Chowla.Ladder.Limit
public import Chowla.Raising.Late

/-! # Supplying the ladder from approximation and the marked theorem

The fixed terminal depth is selected after the correlation threshold and
before the original length or ambient center. All remaining analytic
bounds are uniform in those last two variables.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hm : ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x) :
    ∀ᶠ X : ℝ in atTop, Late W X a b c 1 1 J := by
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp hm
  obtain ⟨M,_,ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [fixed_eventually hθ hp,space_eventually J,
    R_tendsto.eventually_ge_atTop (32*4096),R_tendsto.eventually_ge_atTop (32*(128*B)),
    height_tendsto.eventually_ge_atTop (2*M),eventually_ge_atTop (8*x₀),hraise]
    with X h₁ e h₂ h₃ h₄ h₅ hr
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  refine ⟨_,d.sound e.gt.le hb rfl,?_,?_⟩
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' (fun x hx => h₀ x (by linarith)) hi hk

theorem terminal_supply (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) : TerminalSupply W c := by
  intro b hb
  obtain ⟨a,A,B,J,hp,hJ,hj,h⟩ := hm.choose b
  refine ⟨a,1,1,J,hp.pos,by norm_num,by norm_num,hJ,?_⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (late hθ hn ha hc hc' hb hp hj h)

end Chowla.Ladder
