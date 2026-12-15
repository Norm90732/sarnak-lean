module

public import Chowla.Prefix.Words
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Assembling the row records for every prefix

The decoder, the alphabet and the estimate of its cost are all obtained
from a pair of actual block codes. No uniform error in the suffix label
is needed.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scale

variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ι → Slot}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}
    {Q P K M : ℕ} {U V ε δ B₀ R D t τ : ℝ}
    {A : Finset ℕ} {cut : Cut} {Y : Obs}
    (G : Scale s Q P K) (hw : Sample.SeedWeights A U V ε Q)
    (a : ∀ b, Ascent.Code (G.H b)) (z : ∀ b, Ascent.Code (P * G.H b))

def rowCost (cut : Cut) (j : J → Bin) (δ : ℝ) (Y : Obs) : ℝ :=
  ∑ b, prior s b * Row.price cut (G.T b) P j ((G.family (ofWeights hw)).W b)
    (a b) (z b) δ Y

theorem messages [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P)
    (hfit : ∀ b, Fit cut (3*P*(G.T b*128)) Y τ)
    (hc : Rows.maxWeight P B₀ R * τ ≤ δ) :
    G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let hn : ∀ b, Nonempty (Row.Letter (a b)) := fun b => ⟨Row.pick (a b) 0 0⟩
  let σ (b) := Rows.Alphabet (Row.Letter (z b)) (3*K).factorial j
  let r : Combine.Records (G.family (ofWeights hw)) B₀ σ := {
    pick := fun b => (l b).record (Row.pick (z b))
    row := fun b => (l b).decode (Row.unpack (a b)) (Row.unpack (z b))
    decodes := fun b => (l b).decodes _ _ (Row.one (a b)) }
  refine ⟨σ, inferInstance, r, fun b => Row.size (z b) hK g hlog (hz b) (l b).separate, ?_⟩
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (StageBins.prior_nonneg s b)
  exact Row.bound (l b) (a b) (z b) (G.time_pos b) (hfit b) hr (ha b) le_rfl hc

theorem messages_eventually [NeZero M]
    (g : Bins.SeparatedBand K P j) (hK : 200 ≤ K) (hlog : log P ≤ K)
    (l : ∀ b, Rows.Setting M P (G.H b) (3*K).factorial j
      ((G.family (ofWeights hw)).W b) B₀ R δ)
    (hr : Rows.Rate B₀ R δ D t)
    (ha : ∀ b, log (((a b).book.card*(a b).book.card:ℕ):ℝ) + 18 ≤ t * G.H b * δ)
    (hz : ∀ b, (K:ℝ)^6 * log (z b).book.card ≤ P) :
    ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      G.Messages hw cut B₀ (G.rowCost hw a z cut j δ Y) Y := by
  let w := Rows.maxWeight P B₀ R
  obtain ⟨b⟩ := (inferInstance : Nonempty (Label s))
  have hw₀ : 0 ≤ w := (l b).cap_nonneg
  have hw₁ : 0 < w + 1 := by linarith
  have ht := div_pos hr.small hw₁
  have hlim : ∀ᶠ Y in (Ascent.fits cut : Filter Obs),
      ∀ b, Fit cut (3*P*(G.T b*128)) Y (δ/(w+1)) :=
    Filter.eventually_all.mpr fun _ => Ascent.eventually_fit cut _ ht
  have hprec : w * (δ/(w+1)) ≤ δ :=
    (mul_le_mul_of_nonneg_right (show w ≤ w+1 by linarith) ht.le).trans_eq
      (mul_div_cancel₀ _ hw₁.ne')
  exact hlim.mono fun _ hf => G.messages hw a z g hK hlog l hr ha hz hf hprec

end Scale

end Chowla.Prefix
