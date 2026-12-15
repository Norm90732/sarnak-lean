module

public import Chowla.Bipartition.Graph
public import Chowla.Bipartition.Palette
public import Chowla.Terminal.Rate

/-! # Uniform costs of the directed cut and the common automorphism -/

@[expose] public section
noncomputable section
open Finset Module Filter

namespace Chowla.Bipartition
open Lift Lift.Poly PrimeTwist.Spectrum MarkedGraph Terminal Ladder

/-- One increase of the exponent pays both for the palette and for
the interpolation on the reversed edges. -/
structure Room (x : ℝ) (m d k : ℕ) : Prop where
  lower : 6 ≤ rate x k
  large : 1 ≤ Real.log (R x)
  width : ((3*(m*m)+3:ℕ):ℝ) ≤ Real.log (R x)
  inverse : reverseCost d 1 ≤ rate x k

variable {x p : ℝ} {m d k : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℚ L]

theorem eventually_room (m d : ℕ) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop, Room x m d k := by
  filter_upwards [(rate_atTop k hk).eventually_ge_atTop 6,
    tendsto_log_R.eventually_ge_atTop 1,
    tendsto_log_R.eventually_ge_atTop ((3*(m*m)+3:ℕ):ℝ),
    (rate_atTop k hk).eventually_ge_atTop (reverseCost d 1)] with x h₁ h₂ h₃ h₄
  exact ⟨h₁,h₂,h₃,h₄⟩

theorem Room.period (h : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k)) :
    2*((palette e p).card:ℝ)*rate x k ≤ rate x (k+1) := by
  have hc := palette_cost e h.lower
    ((Real.exp_le_exp.mpr hp).trans_eq (Real.exp_log (rate_pos ..)))
  refine (mul_le_mul_of_nonneg_right hc (rate_pos ..).le).trans ?_
  rw [← pow_succ]
  exact rate_nat_pow h.width (by linarith [h.large]) k

theorem Room.reverse (h : Room x m d k) :
    reverseCost d (rate x k) ≤ rate x (k+1) := by
  have hu := mul_le_mul_of_nonneg_right h.inverse (rate_pos x k).le
  have hq : (2:ℝ) ≤ Real.log (R x) := by
    have hw := h.width
    push_cast at hw
    linarith [sq_nonneg (m:ℝ)]
  exact le_trans (b := rate x k ^ 2) (by unfold reverseCost at *; linarith)
    (rate_nat_pow (by simpa using hq) (by linarith) k)

variable {α ι : Type*} [Fintype α] [Fintype ι] {E : Edges α} {z : α → ℕ}
    {f : α → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q H : ℝ} {B : Bracket ι}
    {v : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ι → ℝ}
    {w : (L ≃ₗ⁅ℚ⁆ L) → Bool → α → ℕ → ℝ}

theorem Room.select (u : Room x m d k) (e : Basis (Fin m) ℚ L)
    (hp : p ≤ Real.log (rate x k))
    (hg : Graph E z f U X h Q (1/rate x k)) (hU : 0 < U.card) (hh : 0 < H)
    (hedge : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ φ b, (φ,b) ∈ palette e p ∧
      DirectedEdge B d b (v φ) (w φ) (fun i => position h (z i)) Q H (rate x k) i l r s) :
    ∃ φ b, (φ,b) ∈ palette e p ∧ ∃ σ : α → Bool, ∃ D : Edges α, D ≤ E ∧
      Graph D z f U X h Q (1/rate x (k+1)) ∧
      Raw B d b D (fun i => position h (z i))
        (fun i => v φ (σ i) i) (fun i => w φ (σ i) i) Q H (rate x (k+1)) := by
  let T := rate x (k+1) / rate x k
  have ht := rate_mono u.large (Nat.le_succ k)
  have hc : 2*((palette e p).card:ℝ) ≤ T :=
    (le_div_iff₀ (rate_pos ..)).mpr (u.period e hp)
  have ht' : 1 ≤ T := (one_le_div (rate_pos ..)).mpr ht
  have he : ∀ ⦃i l r s⦄, (r,s) ∈ E i l → ∃ a ∈ palette e p,
      DirectedEdge B d a.2 (v a.1) (w a.1) (fun i => position h (z i)) Q H (rate x k)
      i l r s := by
    intro i l r s he
    obtain ⟨φ,b,hb,hw⟩ := hedge he
    exact ⟨(φ,b),hb,hw⟩
  obtain ⟨⟨φ,b⟩,ha,σ,D,hs,hd,hr⟩ := selectGraph (b := Prod.snd)
    (v := fun a => v a.1) (w := fun a => w a.1) hg
    (one_div_pos.mpr (rate_pos ..)) hU ht' hc hh (rate_pos ..).le ht u.reverse he
  have heq : 1 / rate x k / T = 1 / rate x (k+1) := by
    have hk := rate_pos x k
    have hk' := rate_pos x (k+1)
    unfold T
    field_simp
  rw [heq] at hd
  exact ⟨φ,b,ha,σ,D,hs,hd,hr⟩

end Chowla.Bipartition
