module

public import Chowla.CentralLift.Transport
public import Chowla.CentralLift.One
public import Chowla.Lift.Process

/-! # Accumulating central corrections in the original variable -/

@[expose] public section
noncomputable section
open Finset Chowla.Lift Chowla.Paths
namespace Chowla.CentralLift.Geometry

variable {α ι : Type*} {F : Geometry α ι} {E G : Edges α} {m r n : ℕ} {τ ψ : α → Coeff}
  {σ θ Y β C t d : ℝ}

abbrev start (F : Geometry α ι) : System α ι := F.system 1 0

lemma sized_system (h : Sized F.start σ θ) (m : ℕ) (τ : α → Coeff) :
    Sized (F.system m τ) σ θ := by
  obtain ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩ := h
  exact ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩

lemma Corrects.respects (h : F.Corrects E m τ) (he : F.Respects E) :
    (F.system m τ).Respects E := by
  refine ⟨he.1,?_⟩
  intro x y p q hp
  obtain ⟨c,A,hA⟩ := he.2 hp
  obtain ⟨B,hB⟩ := (h.2 hp hA).normal
  exact ⟨c,B,A,hA,hB⟩

lemma Corrects.combine (h : F.Corrects E m τ) (hle : G ≤ E)
    (k : Lifted (F.system m τ) G r ψ) :
    F.Corrects G (m*r) (fun x => τ x + shift m (ψ x)) := by
  constructor
  · intro x i hi
    simp only [Pi.add_apply,h.1 x i hi,shift,k.1 x i hi,mul_zero,add_zero]
  intro x y p q hp c A hA
  obtain ⟨B,hB⟩ := (h.2 (hle x y hp) hA).normal
  have hl := k.2 hp (c := c) (A := B) ⟨A,hA,hB⟩
  intro i hi hd
  obtain ⟨z,hz⟩ := hl i hi hd
  refine ⟨z,?_⟩
  have hb := hB.2 i hi hd
  simp only [Pi.add_apply,Pi.sub_apply,shift,Nat.cast_mul,mul_pow] at hb hz ⊢
  linear_combination hb + (m:ℤ)^i * hz

/-- The iteration invariant. The correction is always integral in the
original variable, whereas the graph gets sparser at each step. -/
def Progress (F : Geometry α ι) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (τ : α → Coeff), F.pos.Q^n ≤ m ∧ F.Corrects E m τ

theorem Progress.initial (F : Geometry α ι) (E : Edges α) : F.Progress 0 E := by
  refine ⟨1,0,by simp,fun _ _ _ => rfl,?_⟩
  intro x y p q hp c A hA i hi hd
  simp

theorem Progress.sub (h : F.Progress n E) (hle : G ≤ E) : F.Progress n G := by
  obtain ⟨m,τ,hl,hτ,h⟩ := h
  exact ⟨m,τ,hl,hτ,fun {x y _ _} hp => h (hle x y hp)⟩

theorem Respects.sub (h : F.Respects E) (hle : G ≤ E) : F.Respects G :=
  ⟨fun {x y _ _} hp => h.1 (hle x y hp),fun {x y _ _} hp => h.2 (hle x y hp)⟩

variable [Fintype α] [DecidableEq α]

theorem Progress.advance (S : Separation F) {U W : Finset α} {V : ℕ → Finset α}
    (h : F.Progress n E) (he : F.Respects E)
    (hsize : Sized F.start σ (supply t β))
    (hfew : (S.marks 1 one_pos 0).Few) (hroom : (S.marks 1 one_pos 0).Room)
    (hsym : Balanced E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q)
    (hd : Design (1/Y) (kernel Y F.pos.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.pos.N) (kernel Y F.pos.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24*(1 + F.J₀)*σ ≤ t^3) (hr : Round F.pos.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.pos.N * (Y * F.pos.N^2) ∧
      F.Progress (n+1) G := by
  obtain ⟨m,τ,hQ,hτ⟩ := h
  have hposQ := F.pos.Qpos
  have hm : 0 < m := Nat.cast_pos.mp ((pow_pos hposQ n).trans_le hQ)
  unfold Round at hr
  obtain ⟨G,hG,hs,hc,r,hpr,ψ,hψ⟩ := (S.marks m hm τ).single
    (sized_system hsize m τ) (hτ.respects he) hfew hroom hsym hpos hd hmaj hσ hsmall
    hr.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hr.major
  refine ⟨G,hG,hs,hc.trans (mul_le_mul_of_nonneg_right hr.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),m*r,_,?_,hτ.combine hG hψ⟩
  rw [pow_succ,Nat.cast_mul]
  exact mul_le_mul hQ (F.pos.band _ hpr).1 hposQ.le (Nat.cast_nonneg _)

end Chowla.CentralLift.Geometry
