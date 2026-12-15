module

public import Chowla.Ladder.Start
public import Chowla.Ladder.Index

/-! # Applying the single-step estimate to two fixed exterior marks -/

@[expose] public section
noncomputable section

open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The selected band exhausts the prescribed half-open range. -/
def Full (P : Finset ℕ) (k : ℕ) (ξ : ℝ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → (2:ℝ)^k ≤ p → (p:ℝ) < (2:ℝ)^k * (2:ℝ)^ξ → p ∈ P

/-- The estimate of §A.3 at a prescribed pair of lower lengths. -/
def Selector (W : Waves) (Z : ℝ) (H ℓ : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Word, NormBound f →
    ∃ (k : ℕ) (P Q : Finset ℕ) (ε : ℝ), Index H k ∧
      Narrow P k (width δ) ∧ Full P k (width δ) ∧ Narrow Q (k-ℓ) (width δ) ∧
      ε ≤ goal δ ∧ Removes W f P Z H ε ∧ Removes W f Q Z H ε ∧
      Removes W f P ((2:ℝ)^ℓ*Z) (2^ℓ*H) ε

/-- The estimate of §A.5 for the first dyadic endpoint. -/
def RaiseAt (W : Waves) (Z : ℝ) (H : ℕ) (δ : ℝ) : Prop :=
  ∀ (k : ℕ) (P : Finset ℕ), Index H k → Narrow P k (width δ) → Full P k (width δ) →
    (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k) →
    Real.log ((2:ℝ)^k) ≤ (H:ℝ)^(1/10:ℝ) →
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) → goal δ ≤ width δ → width δ ≤ 1 →
    Raised W P Z ((2:ℝ)^k*Z) H (2^k*H) (width δ) (z δ)

/-- The size assumptions keep both sets disjoint from every dyadic
prime used below the target T. -/
structure Exterior (A B : Finset ℕ) (T : ℕ) : Prop where
  first : ∀ p ∈ A, Nat.Prime p
  second : ∀ q ∈ B, Nat.Prime q
  separate : Disjoint A B
  mass₁ : 2 ≤ mass A
  mass₂ : 2 ≤ mass B
  large₁ : ∀ p ∈ A, fence T ≤ Real.log p
  large₂ : ∀ p ∈ B, fence T ≤ Real.log p

variable {W : Waves} {A B P : Finset ℕ} {Z c δ s : ℝ} {H T ℓ k : ℕ}

theorem Exterior.norm (e : Exterior A B T) :
    NormBound (fixed A B) := fixed_norm e.first e.second e.separate e.mass₁ e.mass₂

theorem Exterior.sign (e : Exterior A B T) (hn : Narrow P k (width δ))
    (hδ : Small δ) (hk : (k:ℝ)+1 ≤ fence T) :
    ∀ p ∈ P, ∀ n, fixed A B (p*n) = -fixed A B n := by
  intro p hp n
  have hlt := (hn.log_lt hδ.width_one hp).trans_le hk
  exact fixed_sign (hn.prime p hp) e.first e.second
    (fun h => hlt.not_ge (e.large₁ p h)) (fun h => hlt.not_ge (e.large₂ p h)) n

/-- Conditions that depend on H alone, supplied uniformly on a tail. -/
structure Usable (c : ℝ) (H : ℕ) : Prop where
  ready : Ready c H
  pos : 0 < H
  index : ∀ k ℓ : ℕ, Index H k → Gap H ℓ →
    ℓ < k ∧ (H:ℝ)^(1/20:ℝ) ≤ Real.log ((2:ℝ)^k)

theorem usable_eventually (hc : 0 < c) (hc' : c < 1) :
    ∀ᶠ H : ℕ in atTop, Usable c H := by
  filter_upwards [always_ready hc hc',eventually_gt_atTop 0,index_eventually] with H h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem band_below_sqrt (hi : Index H k) (ht : H ≤ T)
    (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2) :
    (2:ℝ)^k ≤ Real.sqrt (Real.log Z) := by
  have hp := Real.log_pos hz
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_sqrt hp.le,Real.log_pow]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith [hi.fence_bound ht,mul_le_of_le_one_right (Nat.cast_nonneg k) h₂]

/-- The actual length and center both multiply by 2^ℓ. The same marked
function survives this move without any additional error. -/
theorem one_change (e : Exterior A B T) (hu : Usable c H) (ht : H ≤ T)
    (g : Gap H ℓ) (hz : 1 < Z) (hf : fence T ≤ Real.log (Real.log Z) / 2)
    (sel : Selector W Z H ℓ (threshold c H)) (raise : RaiseAt W Z H (threshold c H))
    (hs : 1 ≤ s) (hs' : s ≤ 2)
    (hstart : threshold c H ≤ best W (fixed A B) Z H s) :
    threshold c (2^ℓ*H) ≤
      best W (fixed A B) ((2:ℝ)^ℓ*Z) (2^ℓ*H) (target s (threshold c H)) := by
  obtain ⟨k,P,Q,ε,hi,hp,hfull,hq,he,h₁,h₂,h₃⟩ := sel (fixed A B) e.norm
  have hd := hu.ready.small
  have hh := hu.pos
  have hx : 0 < Z := by linarith
  have hℓ : 0 < ℓ := by
    by_contra! hz
    have h := g.lower
    simp [show ℓ = 0 by omega] at h
    omega
  obtain ⟨hl,hlow⟩ := hu.index k ℓ hi g
  have hk := hi.fence_bound ht
  have hk' : (↑(k-ℓ):ℝ)+1 ≤ fence T :=
    le_trans (add_le_add_left (Nat.cast_le.mpr (Nat.sub_le k ℓ)) 1) hk
  have D : Inputs W (fixed A B) P Q Z ((2:ℝ)^ℓ*Z) ((2:ℝ)^k*Z)
      H (2^ℓ*H) (2^k*H) (threshold c H) ε :=
    ⟨hp.edge hx hh (width_nonneg _) hd.width_one,
      hq.shifted_edge hl.le hx hh (width_nonneg _) hd.width_one,
      hp.disjoint hq hl.le hℓ hd.width_one,e.sign hp hd hk,e.sign hq hd hk',
      hd,hh,by positivity,he,e.norm.local hd.pos W P Z H,h₁,h₂,h₃,
      raise k P hi hp hfull hlow (hi.log_upper hh) (band_below_sqrt hi ht hz hf)
        hd.goal_le_width hd.width_one⟩
  exact (hu.ready.next ℓ g.lower).trans (D.change hs hs' hstart)

end Chowla.Ladder
