module

public import Chowla.Gram.Weighted
public import Chowla.Ladder.Parameters
public import Chowla.Raising.Inputs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The selected prime bands for the weighted change of length -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic Ladder
open Law (primes)
open Raise (Relative AtomNet)

/-- At each fixed mesh the logarithmic covering number grows at most
like some power of the logarithm of the block length. -/
structure PolyNet (W : Waves) : Prop where
  relative : Relative W
  cover : ∀ η : ℝ, 0 < η → ∃ A : ℕ,
    ∀ᶠ h : ℕ in atTop, AtomNet W h η (Real.log h ^ A)

/-- Selected bands for changing lengths from H to B*H through a
common upper length (C*B)*H. -/
structure Choice (W : Waves) (B H : ℕ) (X δ : ℝ) (L : ℕ) (κ : ℝ)
    (C : ℕ) (P Q : Finset ℕ) : Prop where
  base : 2 ≤ C
  large : Real.log H ^ L ≤ (C:ℝ)
  small : (↑(2*(C*B)):ℝ) ≤ (H:ℝ)^(1/100:ℝ)
  prime : ∀ p ∈ P, Nat.Prime p
  prime' : ∀ q ∈ Q, Nat.Prime q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  separate : Disjoint P Q
  range : ∀ p ∈ P, C*B < p ∧ (p:ℝ) < (↑(C*B):ℝ) * (2:ℝ)^(width δ)
  range' : ∀ q ∈ Q, C < q ∧ (q:ℝ) < (C:ℝ) * (2:ℝ)^(width δ)
  coprime : ∀ p ∈ P, p.Coprime ((C*B)*H)
  coprime' : ∀ q ∈ Q, q.Coprime ((C*B)*H)
  dense : ((primes (C*B)).card:ℝ) ≤ κ * P.card
  cap : ∀ p ∈ P, weight P p * (primes (C*B)).card ≤ κ
  count : (↑(C*B):ℝ) ≤ 8 * Real.log (↑(C*B):ℝ) * (primes (C*B)).card
  remove : Removes W (Wave.weighted H) P X H (goal δ)
  cross₁ : Removes W (Wave.weighted H) Q X H (goal δ)
  cross₂ : Removes W (Wave.weighted H) P ((B:ℝ)*X) (B*H) (goal δ)
  remove' : Removes W (Wave.weighted H) Q ((B:ℝ)*X) (B*H) (goal δ)

variable {W : Waves} {h : ℕ} {η R A : ℝ}

/-- The relative atom dictionary supplies the moving product dictionary. -/
lemma loose_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) : LooseNet W h R η := by
  obtain ⟨D,hd,hcard,hm,hclose⟩ := hn
  have hD : 0 < D.card := card_pos.mpr hd
  refine ⟨D, ⟨hd,hη,fun d hd v _ => W.bound (hm d hd) v,?_⟩,?_⟩
  · intro z a ha
    obtain ⟨d,hd,hc⟩ := hclose _ (hw.read_mem z ha)
    refine ⟨d,hd,fun v hv => ?_⟩
    rw [norm_sub_rev]
    exact hc v (mem_range.mp hv)
  · rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,Nat.cast_ofNat]
    linarith

lemma small_of_atom (hw : Relative W) (hn : AtomNet W h η A) (hη : 0 ≤ η)
    (hR : Real.log 4 + 2*A ≤ R) (he : η ≤ 1/R) : SmallNet W h R := by
  obtain ⟨D,hd,hc⟩ := loose_of_atom hw hn hη hR
  exact ⟨D,η,hd,he,hc⟩

end Chowla.Gram
