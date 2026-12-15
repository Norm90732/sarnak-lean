module

public import Chowla.Lift.One
public import Chowla.Paths.Stage

/-! # Keeping the total integer multiplier through the lifting process -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Paths
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ H Y Q t d β C : ℝ}
  {X φ : α → ℝ} {P : Finset ℕ} {k n : ℕ}

def frame (h : Positions E X P Y Q) (k : ℕ) (hH : 0 < H) (φ : α → ℝ) : Frame α :=
  ⟨k,Q,H,P,X,φ,h.hQ,hH,h.primes,h.band,h.sep⟩

theorem frame_respects (h : Positions E X P Y Q) (hH : 0 < H)
    (hφ : Phase E φ k (1 / (10*H))) : (frame h k hH φ).Respects E := by
  intro x y p q hp
  refine ⟨(h.labels hp).1,(h.labels hp).2,?_,?_⟩
  · exact (h.loc hp).trans (le_of_eq (show Q/10 = 1/10 * Q by ring))
  exact (hφ hp).mono (le_of_eq (show 1/(10*H) = 1/10 / H by ring))

def shifted (F : Frame α) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ) : Frame α :=
  { F with H := H, hH := hH, φ := ψ }

/-- The lift multiplier is carried integrally. Only a lower bound for its
growth and exact equality modulo one are needed after the last round. -/
def Progress (F : Frame α) (σ θ : ℝ) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (H : ℝ) (hH : 0 < H) (ψ : α → ℝ),
    F.Q^n ≤ m ∧ H = m * F.H ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
    Sized (shifted F H hH ψ) σ θ ∧ (shifted F H hH ψ).Respects E

theorem Progress.initial (h : Sized F σ θ) (he : F.Respects E) : Progress F σ θ 0 E := by
  refine ⟨1,F.H,F.hH,F.φ,by simp,by simp,?_,h,he⟩
  exact fun x => Near.of_abs (by simp)

theorem Progress.sub (h : Progress F σ θ n E) (hle : G ≤ E) : Progress F σ θ n G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,h4,h5⟩ := h
  exact ⟨m,H,hH,ψ,h1,h2,h3,h4,fun {x y _ _} hp => h5 (hle x y hp)⟩

theorem Progress.final (h : Progress F σ θ n E) :
    ∃ (m : ℕ) (ψ : α → ℝ), F.Q^n ≤ m ∧ (∀ x, Near (m * ψ x - F.φ x) 0) ∧
      Phase E ψ F.d (1 / (10 * (m * F.H))) := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,_,h5⟩ := h
  refine ⟨m,ψ,h1,h3,?_⟩
  intro x y p q hp
  exact (h5 hp).2.2.2.mono (le_of_eq (show 1/10/H = 1/(10*(m*F.H)) by rw [h2]; ring))

theorem progress_lift {m r : ℕ} {ψ ψ' : α → ℝ}
    (hd : 0 < F.d) (hH : 0 < H)
    (h₁ : F.Q^n ≤ m) (h₂ : H = m * F.H) (h₃ : ∀ x, Near (m * ψ x - F.φ x) 0)
    (hs : Sized (shifted F H hH ψ) σ θ)
    (hr : r ∈ F.P) (hp : ∀ x, Near ((r : ℝ)^F.d * ψ' x - ψ x) 0)
    (he : ((shifted F H hH ψ).lifted r hr ψ').Respects E) :
    Progress F σ θ (n+1) E := by
  have hQ := F.Qpos
  have hpow : F.Q ≤ (r : ℝ)^F.d := (F.band _ hr).1.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (F.hQ.trans (F.band _ hr).1)
      (show 1 ≤ F.d from hd))
  refine ⟨m*r^F.d,(r:ℝ)^F.d * H,mul_pos (hQ.trans_le hpow) hH,ψ',?_,?_,?_,
    hs.lift hr ψ',he⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_succ]
    exact mul_le_mul h₁ hpow hQ.le (Nat.cast_nonneg _)
  · rw [h₂,Nat.cast_mul,Nat.cast_pow]
    ring
  intro x
  have h := ((hp x).nat_mul m).add (h₃ x)
  rw [mul_zero,zero_add,mul_sub,sub_add_sub_cancel,← mul_assoc] at h
  simpa only [Nat.cast_mul,Nat.cast_pow] using h

def supply (t β : ℝ) := (t^3/4)*β/3000

def Round (N t d σ β : ℝ) : Prop :=
  StageParams N t d σ (t^3/4) (supply t β)
    (N^(-(1:ℝ)/10000)) (600*N^(-(1:ℝ)/10000)/(t^3/4))

theorem strong_gap (ht : 0 < t) (hβ : 0 < β) : 600*supply t β/(t^3/4) < β/4 := by
  rw [show 600*supply t β/(t^3/4) = β/5 by unfold supply; field_simp; norm_num]
  linarith

theorem Progress.advance [Fintype α] [DecidableEq α]
    {U W : Finset α} {V : ℕ → Finset α}
    (hp : Progress F σ (supply t β) n E) (hk : 0 < F.d)
    (hsym : Balanced E) (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.N) (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hround : Round F.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.N * (Y * F.N^2) ∧
      Progress F σ (supply t β) (n+1) G := by
  obtain ⟨m,H,hH,ψ,h1,h2,h3,hs,he⟩ := hp
  unfold Round at hround
  obtain ⟨G,hG,hb,hl,r,hr,ψ',hψ',he'⟩ := hs.single he hsym hpos hd hmaj hσ
    hround.small hround.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hround.major
  exact ⟨G,hG,hb,hl.trans (mul_le_mul_of_nonneg_right hround.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),progress_lift hk hH h1 h2 h3 hs hr hψ' he'⟩

end
end Chowla.Lift
