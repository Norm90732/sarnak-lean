module

public import Chowla.Gram.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Two-band removal on the harmonic ladder

For the large-prime regime the hypotheses only involve net sizes, the
reciprocal masses, the periods and lower bounds on the block length and
the primes. No correlation hypotheses on the arithmetic function enter.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Gram
open Erase (modulus)
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f : Word} {X Y ε R : ℝ} {h k : ℕ}

/-- Common prime and period bounds for the two levels. -/
structure Large (s : Finset ι) (P : ι → Finset ℕ)
    (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  reciprocal : ∀ i ∈ s, (mass (P i))⁻¹ ≤ R
  period : ∀ i ∈ s, (modulus (P i):ℝ)^2 ≤ min X Y / 32
  lower : ∀ i ∈ s, ∀ p ∈ P i, max h k ≤ p

/-- Geometric conditions and the two covering-number estimates. -/
structure Windows (W : Waves) (X Y : ℝ) (h k : ℕ) (R : ℝ) : Prop where
  scale : 1 ≤ R
  length : 3*R^9 ≤ min (h:ℝ) k
  center : 64*(h:ℝ) ≤ X
  center' : 64*(k:ℝ) ≤ Y
  net : SmallNet W (3*h) R
  net' : SmallNet W (3*k) R

lemma pair_size {a b c : ℝ} (ha : a^2 ≤ c) (hb : b^2 ≤ c) : a*b ≤ c := by
  linarith only [ha,hb,sq_nonneg (a-b)]

private lemma large_off (hp : Bands s P w) (hl : Large s P X Y h k R)
    {H : ℕ} {Z : ℝ} (hh : 0 < H) (hr : 1 ≤ R) (hH : 3*R^9 ≤ H)
    (hH' : H ≤ max h k) (hz : 64*(H:ℝ) ≤ Z) (hz' : min X Y ≤ Z)
    (hn : SmallNet W (3*H) R) :
    ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Z H (P i) (P j) (49152/R) := by
  intro i hi j hj hne
  refine off_diagonal hn hh hr (hp.prime i hi) (hp.nonempty i hi) (hl.reciprocal i hi)
    (scale_large hr hH fun p hm => hH'.trans (hl.lower i hi p hm))
    (hp.prime j hj) (hp.nonempty j hj) (hl.reciprocal j hj) (hp.disjoint hi hj hne) ?_ hz
  rw [Nat.cast_mul]
  exact (pair_size (hl.period i hi) (hl.period j hj)).trans
    (div_le_div_of_nonneg_right hz' (by norm_num))

/-- The simultaneous removal theorem, with explicit constants. -/
theorem four (hw : ∀ i ∈ s, 0 ≤ w i) (he : 0 ≤ ε)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w) (hc : Windows W X Y h k R)
    (hl : Large s P X Y h k R) (hl' : Large s Q X Y h k R)
    (hb : 4 * (100 * (768 + 49152/R * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε := by
  have hr := hc.scale
  have hr' : 0 < R := zero_lt_one.trans_le hr
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hc.length
  have hh : 0 < h := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₁)
  have hk : 0 < k := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ)<3*R^9) h₂)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hc.center
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hc.center'
  exact four_of_offdiag hw (by positivity) he hx hh hy hk hf hp hq
    (large_off hp hl hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hq hl' hh hr h₁ (le_max_left ..) hc.center (min_le_left ..) hc.net)
    (large_off hp hl hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    (large_off hq hl' hk hr h₂ (le_max_right ..) hc.center' (min_le_right ..) hc.net')
    hb

end Chowla.Gram
