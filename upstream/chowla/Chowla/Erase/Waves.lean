module

public import Chowla.Erase.Words
public import Chowla.Law.Jensen
import Mathlib.Tactic.Ring

/-! # Unmarking the largest wave pairing

The maximizing wave is selected from the unweighted word alone.
A single real array per possible word is therefore enough, regardless
of the size of the finite wave family.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}
variable {J : Type*} [Fintype J] [Nonempty J]

lemma primeGap_same_row (hs : (primes P).Nonempty) (a : ℕ → ℝ) (X n : ℕ) :
    (P : ℝ) * primeGap P (fun _ => a) n =
      ∑ i : Fin P, (markMean P X (n+i.val) - 1) * a i.val := by
  rw [primeGap, expect_comm]
  calc
    _ = ∑ v ∈ range P, 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v := by
      simpa only [card_range] using card_mul_expect (range P)
        (fun v => 𝔼 p ∈ primes P, (Erase.mark p (n+v) - 1) * a v)
    _ = _ := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun i _ => ?_
      rw [← expect_mul, expect_sub_distrib, expect_const hs, markMean]

namespace WaveCode

/-- Test the real supporting wave for a dictionary entry. Only the
amplitude is clipped, to allow unused entries outside the unit ball. -/
def array (W : J → Fin P → ℂ) (d : ↥D) (_p v : ℕ) : ℝ :=
  if h : v < P then
    clip (d.val ⟨v,h⟩) * selectedWave W d.val ⟨v,h⟩
  else 0

lemma abs_array (W : J → Fin P → ℂ) (hW : ∀ j i, ‖W j i‖ ≤ 1)
    (d : ↥D) (p : ℕ) (_hp : p ∈ primes P) (v : ℕ) (hv : v ∈ range P) :
    |array W d p v| ≤ 1 := by
  rw [array, dite_eq_left (mem_range.mp hv), abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    ((abs_selectedWave_le W _ _).trans (hW _ _))).trans (abs_clip _)

/-- Pick the observed word, without any residue information in the entry. -/
def pick (hD : Slides P C D) (X n : ℕ) : ↥D := ⟨word P C X n, hD X n⟩

lemma array_pick (W : J → Fin P → ℂ) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) (i : Fin P) :
    array W (pick hD X n) 0 i.val =
      C X (n+i.val) * waveTest W (fun _ _ => 1) C i X n := by
  rw [array, dite_eq_left i.isLt]
  have hw : (waveWord (fun _ _ => 1) C X n : Fin P → ℝ) = word P C X n := by
    funext i
    exact one_mul _
  simp only [pick, word, clip_eq_of_abs_le_one (hC _ _), waveTest, hw, one_mul]

lemma gap_support (hs : (primes P).Nonempty) (W : J → Fin P → ℂ)
    (hC : UnitBound C) (hD : Slides P C D) (X n : ℕ) :
    waveMax W (fun _ _ => 1) C X n - waveMax W (markMean P) C X n ≤
      (P:ℝ) * |primeGap P (array W (pick hD X n)) n| := by
  let g : Obs := fun X n => markMean P X n * C X n
  have hg : waveMax W (fun _ _ => 1) g X n = waveMax W (markMean P) C X n := by
    have hw : (waveWord (fun _ _ => 1) g X n : Fin P → ℝ) = waveWord (markMean P) C X n := by
      funext i
      exact one_mul _
    simp only [waveMax, hw]
  rw [← hg]
  apply (waveMax_sub_le W (fun _ _ => 1) C g X n).trans
  calc
    _ = -((P : ℝ) * primeGap P (array W (pick hD X n)) n) := by
      have hr : array W (pick hD X n) = (fun _ => array W (pick hD X n) 0) := rfl
      rw [hr, primeGap_same_row hs _ X n, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [array_pick W hC hD]
      dsimp only [g]
      ring
    _ ≤ _ := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg _)

end WaveCode

/-- Integral comparison of unnormalized maxima. The price only involves
the number of words, independently of the number of waves. -/
theorem I_waveMax_sub_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) - I u b (waveMax W (markMean P) C) ≤
      P * (b * Erase.price (primes P).card D.card t) := by
  have h₁ := (bdd_const 1).waveMax hC.bdd W
  have hm : Bdd (markMean P) := ⟨2*P, markMean_bound P⟩
  have h₂ := hm.waveMax hC.bdd W
  have hA := WaveCode.abs_array (D := D) W hW
  have hG := (bdd_primeGap hP hs hA (WaveCode.pick hD)).abs
  rw [← I_sub u b h₁ h₂]
  apply (I_mono u b (h₁.sub h₂) ((bdd_const (P : ℝ)).mul hG)
    (WaveCode.gap_support hs W hC hD)).trans
  rw [I_const_mul u b _ hG]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he := I_abs_primeGap u b hP hs hA (WaveCode.pick hD) ht ht'
  rw [Fintype.card_coe] at he
  exact he

/-- The normalized form of the unmarking estimate for wave maxima. -/
theorem I_waveMax_one_le_markMean (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    (hC : UnitBound C) (hD : Slides P C D) (W : J → Fin P → ℂ)
    (hW : ∀ j i, ‖W j i‖ ≤ 1) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (waveMax W (fun _ _ => 1) C) / P ≤ I u b (waveMax W (markMean P) C) / P +
      b * Erase.price (primes P).card D.card t := by
  have hp : 0 < (P : ℝ) := by exact_mod_cast hP
  rw [add_comm, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ hp, mul_comm _ (P : ℝ)]
  exact I_waveMax_sub_markMean u b hP hs hC hD W hW ht ht'

end Chowla.Law
