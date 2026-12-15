module

public import Chowla.Extract.Swap
public import Chowla.Sieve.Windows
public import Chowla.Sieve.Limit
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlling the transposed pattern by the Gowers norm of the rows

The prime comparison uses a nonnegative majorant for a squared sample.
For a window of length M, the chosen prime characteristic lies between
4M and 8M. The normalization loss is linear in the upper bound for M/P. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Sieve

variable {M N P R k s K L : ℕ} {S T : Finset ℕ} {B : ℤ → ℂ} {A η δ : ℝ}

def sampleCost (A : ℝ) : ℝ := 8 * (8 * A) * 8^2

def patternCost (A : ℝ) : ℝ := 9 * sampleCost A

theorem patternCost_pos (hA : 0 < A) : 0 < patternCost A := by
  unfold patternCost sampleCost
  positivity

theorem sample_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hB : ∀ x, ‖B x‖ ≤ 1) (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K)
    (j b : ℕ) :
    ‖sample M S B h a j b‖^2 ≤ sampleCost A * (loss s R * rowNorm s M B j b + η) := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt s hR)).trans_le hP
  have hm : 2*P ≤ M := (Nat.le_mul_of_pos_right _ hK).trans hM
  have hmp : 0 < M := by omega
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (4*M) (by positivity)
  let : Fact q.Prime := ⟨hq⟩
  have hS' (p : ℕ) (he : p ∈ S) : p.Prime ∧ P ≤ p ∧ p < q := by
    obtain ⟨hu,hv,hw⟩ := hS p he
    exact ⟨hu,hv,by omega⟩
  have hn (i : Fin k) : (h i : ZMod q) ≠ 0 := by
    have hkm : K ≤ M := (Nat.le_mul_of_pos_left K (by omega : 0 < 2*P)).trans hM
    have hlt : h i < q := (hh i).2.trans_le (by omega)
    intro he
    exact (hh i).1.ne' ((ZMod.val_natCast_of_lt hlt).symm.trans (by rw [he]; simp))
  have hbnd (p : ℕ) (he : p ∈ S) (v : ℕ) (hv : v ∈ range M) (i : Fin k) :
      v + p * h i < q := by
    have hu := (Nat.mul_le_mul (hS p he).2.2.le (hh i).2.le).trans hM
    have := mem_range.mp hv
    omega
  have hqm : (q : ℝ) ≤ 8 * M := by exact_mod_cast (show q ≤ 8*M by omega)
  have hqp : (q : ℝ) ≤ 8 * A * P := by
    rw [mul_assoc]
    exact hqm.trans (mul_le_mul_of_nonneg_left hratio (by norm_num))
  have hw : finiteSupportGowersNorm s (starts M) (fun x => row B j b x.toNat) =
      rowNorm s M B j b := by
    apply finiteSupportGowersNorm_congr_on
    intro y hy
    unfold row
    rw [Int.toNat_of_nonneg (mem_Ico.mp hy).1]
  have ht := integer_sample_window_bound hks hR hP (fits_starts hlo) S hS'
    (fun _ => (1:ℂ)) (fun _ _ => by simp) h hn hbnd
    (row B j b) (fun i v => conjugationPower (a i) (row B j b v)) (fun _ => hB _)
    (fun i _ => (conjugationPower_norm _ _).trans_le (hB _))
    (by positivity) (by norm_num) hcnt hqp hqm
  simp only [one_mul, hw, mul_add (loss s R)] at ht
  unfold sample sampleCost
  exact ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right
    (herr (by omega : P ≤ q)) _) (by positivity))

/-- The order s need only dominate the number of vertices. The row density
and the ratio of prime and row lengths are the only normalization losses. -/
theorem pattern_sq_bound (hks : k+1 ≤ s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold s R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 ≤ A) (hratio : (M:ℝ) ≤ A * P)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss s R * gowersNorm s (fluctuation s R P 0 q (N := q)) ≤ η)
    (hN : 0 < N) (hT : T.Nonempty)
    (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (h a : Fin k → ℕ) (hh : ∀ i, 0 < h i ∧ h i < K) :
    ‖pattern N S T B h a‖^2 ≤ patternCost A *
      (loss s R * (𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
  refine (interchange_sq hsup hN hT hj S h a).trans ?_
  rw [patternCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 9)
  have hb (j : ℕ) (hj' : j ∈ T) : (𝔼 b ∈ range j, ‖sample M S B h a j b‖^2) ≤
      sampleCost A * (loss s R * (𝔼 b ∈ range j, rowNorm s M B j b) + η) := by
    have hp : (range j).Nonempty := ⟨0, mem_range.mpr (hj j hj').1⟩
    rw [mul_expect, ← expect_const hp η, ← expect_add_distrib, mul_expect]
    exact expect_le_expect fun b _ =>
      sample_sq_bound hks hK hR hP hS hcnt hM hA hratio herr hB h a hh j b
  rw [mul_expect, ← expect_const hT η, ← expect_add_distrib, mul_expect]
  exact expect_le_expect hb

/-- If the energy exceeds the diagonal fraction by δ, it forces a large
moment at order m = 2^s, now averaging only over j and its residues. -/
theorem rows_lower (hs : 0 < s) (hK : 0 < K) (hN : 0 < N)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P)
    (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < 2*P)
    (hcnt : (P:ℝ) ≤ 8 * Real.log P * S.card)
    (hM : 2*P*K ≤ M) (hA : 0 < A) (hratio : (M:ℝ) ≤ A * P)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, 0 < j ∧ N ≤ j*M ∧ j*M ≤ 3*N)
    (hL : ∀ p ∈ S, ∀ j ∈ T, p*j*K ≤ L)
    (hsup : Supported N B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost A))
    (hlarge : δ + ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) <
      energy s K N L S T B) :
    (δ^2 / (2 * patternCost A) / loss (2^s) R) ^ (2^(2^s)) <
      rows (2^s) M T B := by
  have hp : 0 < P := (Nat.zero_lt_one.trans (threshold_gt _ hR)).trans_le hP
  have hSn : S.Nonempty := by
    by_contra he
    simp only [not_nonempty_iff_eq_empty.mp he, card_empty, Nat.cast_zero, mul_zero] at hcnt
    exact (Nat.cast_pos.mpr hp : (0:ℝ) < P).not_ge hcnt
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by positivity : (2:ℕ)^s ≠ 0)
  obtain ⟨h,a,_,hh,hval⟩ :=
    extract_pattern hs hK hN hk.symm hSn hT hsup hB hL hδ.le hlarge
  have hu := pattern_sq_bound hk.symm.le hK hR hP hS hcnt hM hA.le hratio herr
    hN hT hj hsup hB h a hh
  let μ := 𝔼 j ∈ T, 𝔼 b ∈ range j, rowNorm (2^s) M B j b
  have hc := patternCost_pos hA
  have hl := loss_pos (2^s) hR
  have hμ : δ^2 / (2 * patternCost A) / loss (2^s) R < μ := by
    rw [div_lt_iff₀' hl]
    have hu' : δ^2 < patternCost A * (loss (2^s) R * μ + δ^2 / (2 * patternCost A)) :=
      (pow_lt_pow_left₀ hval hδ.le (by decide : (2:ℕ) ≠ 0)).trans_le hu
    have hw := (div_lt_iff₀' hc).mpr hu'
    rw [mul_comm 2, ← div_div] at hw ⊢
    linarith only [hw]
  exact (pow_lt_pow_left₀ hμ (by positivity) (by positivity : (2:ℕ)^(2^s) ≠ 0)).trans_le
    (power_rows hT (fun j h => (hj j h).1) (2^s) M B)

end Chowla.Extract
