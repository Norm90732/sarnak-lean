module

public import Chowla.Rows.Transfer
public import Chowla.Entropy.Average
public import Chowla.Combine.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Estimates for the new prime band and for a prime omitted from it -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {M P p : ℕ} [NeZero M]

def top (P n : ℕ) := markMean P 0 n

theorem top_flags (P) : Flags (primes P) (top P) := by
  intro x y he
  exact expect_congr rfl fun p hp => by simp [Erase.mark, he _ hp]

theorem top_nonneg (P n) : 0 ≤ top P n := markMean_nonneg _ _ _

theorem top_le (P n) : top P n ≤ 2*(P:ℝ) := (le_abs_self _).trans (markMean_bound _ _ _)

theorem other_flags (P p) : Flags ((primes P).erase p) (otherMark P p) := by
  intro x y he
  refine expect_congr rfl fun q hq => ?_
  by_cases h : q = p
  · simp [h]
  simp [Erase.mark, h, he q (mem_erase.mpr ⟨h,hq⟩)]

theorem other_nonneg (P p n) : 0 ≤ otherMark P p n :=
  expect_nonneg fun _ _ => ite_nonneg le_rfl (Erase.mark_nonneg _ _)

theorem other_le (P p n) : otherMark P p n ≤ top P n := by
  refine expect_le_expect fun q _ => ?_
  split
  · exact Erase.mark_nonneg _ _
  exact le_rfl

theorem other_eq (hp : p ∈ primes P) (n) :
    otherMark P p n = top P n - Erase.mark p n / (primes P).card := by
  have he (q : ℕ) : (if q = p then 0 else Erase.mark q n) =
      Erase.mark q n - (if q = p then Erase.mark p n else 0) := by
    split
    · rename_i h
      simp [h]
    simp
  unfold otherMark top markMean
  simp only [he, expect_sub_distrib]
  congr 1
  rw [expect_eq_sum_div_card]
  simp [hp]

theorem top_density (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    Density M M (top P) := by
  refine ⟨dvd_refl _, (top_flags P).depends hd, top_nonneg P, ?_⟩
  have he : Haar.mean M (top P) = 𝔼 p ∈ primes P, Haar.mean M (Erase.mark p) :=
    expect_comm univ (primes P) (fun z : ZMod M => fun q => Erase.mark q z.val)
  rw [he]
  exact (expect_congr rfl (fun q hq => mean_mark M (hd q hq))).trans (expect_const hne _)

theorem top_second (hne : (primes P).Nonempty) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (top P) ≤ 1 + (2*P:ℝ)/(primes P).card := by
  let w (_ : primes P) : ℝ := ((primes P).card : ℝ)⁻¹
  have hpos : (0:ℝ) < (primes P).card := by exact_mod_cast card_pos.mpr hne
  have hw : ∑ p, w p = 1 := by simp [w, nsmul_eq_mul, hpos.ne']
  have he (n) : top P n = ∑ p : primes P, w p * Erase.mark p.val n := by
    rw [sum_coe_sort (primes P) (fun p => ((primes P).card:ℝ)⁻¹ * Erase.mark p n),
      ← mul_sum, inv_mul_eq_div]
    exact expect_eq_sum_div_card _ _
  rw [add_comm, ← sub_le_iff_le_add, ← (top_density hne hd).variance]
  simp_rw [he]
  apply variance_primes M (fun _ h => (mem_primes.mp h).2) hd
    (fun _ => by unfold w; positivity) hw
  intro q
  unfold w
  rw [inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (mem_primes.mp q.property).1.2.le) hpos.le

theorem other_mean (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    Haar.mean M (otherMark P p) = 1 - 1 / ((primes P).card:ℝ) := by
  rw [funext (other_eq hp)]
  simp only [div_eq_mul_inv]
  rw [mean_sub, mean_mul_const, mean_mark M (hd p hp), (top_density ⟨p,hp⟩ hd).integral]

theorem other_second (hp : p ∈ primes P) (hd : ∀ q ∈ primes P, q ∣ M) :
    second M (otherMark P p) ≤ 1 + (2*P:ℝ)/(primes P).card :=
  le_trans (mean_mono M fun _ =>
    pow_le_pow_left₀ (other_nonneg _ _ _) (other_le _ _ _) 2)
    (top_second ⟨p,hp⟩ hd)

end Chowla.Rows
