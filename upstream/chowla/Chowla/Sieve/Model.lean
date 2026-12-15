module

public import Chowla.Sieve.Cylinder
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The block sieve and its divisor expansion -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Sieve

variable {κ ι J : Type*} [DecidableEq ι] [Fintype J]

/-- Fraction of residues that avoid the primes of the block in one coordinate. -/
def density (q : κ → ℕ) (B : Finset κ) : ℝ :=
  ∏ p ∈ B, (1 - (q p : ℝ)⁻¹)

lemma density_pos {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    0 < density q B := by
  refine prod_pos fun p _ => sub_pos.mpr (inv_lt_one_of_one_lt₀ ?_)
  exact_mod_cast show 1 < q p from hq p

/-- Number of hits at the vertex i in the block B. -/
def hits (B : Finset κ) (x : κ → Finset ι) (i : ι) : ℕ :=
  (B.filter fun p => i ∈ x p).card

/-- The block product evaluated on a table of divisibility events. -/
def block (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι)
    (x : κ → Finset ι) : ℝ :=
  (density q B ^ S.card)⁻¹ * ∏ i ∈ S, trunc r (hits B x i)

/-- The real majorant on natural arguments. A row uses ordinary divisibility. -/
def majorant (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (n : ℕ) : ℝ :=
  ∏ j, (density q (B j))⁻¹ * trunc (r j) ((B j).filter fun p => q p ∣ n).card

lemma majorant_nonneg {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p) (B : J → Finset κ)
    (r : J → ℕ) (n : ℕ) : 0 ≤ majorant q B r n := by
  exact prod_nonneg fun _ _ =>
    mul_nonneg (inv_nonneg.mpr (density_pos hq _).le) (trunc_nonneg _ _)

lemma majorant_eq_of_avoids {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ) {n : ℕ}
    (h : ∀ j, ∀ p ∈ B j, ¬ q p ∣ n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  rw [majorant, ← prod_inv_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [filter_eq_empty_iff.mpr (h j)]
  simp

lemma majorant_prime {q : κ → ℕ} {B : J → Finset κ} (r : J → ℕ)
    (hq : ∀ p, 2 ≤ q p) {n : ℕ} (hn : n.Prime)
    (h : ∀ j, ∀ p ∈ B j, q p < n) :
    majorant q B r n = (∏ j, density q (B j))⁻¹ := by
  apply majorant_eq_of_avoids
  intro j p hp hd
  rcases (Nat.dvd_prime hn).mp hd with h1 | h2
  · have := hq p
    omega
  · exact (h j p hp).ne h2

lemma prod_majorant_eq {q : κ → ℕ} {B : J → Finset κ} {r : J → ℕ}
    (S : Finset ι) (n : ι → ℕ) :
    (∏ i ∈ S, majorant q B r (n i)) =
    ∏ j, block q (B j) (r j) S (fun p => S.filter fun i => q p ∣ n i) := by
  simp only [majorant]
  rw [prod_comm]
  refine prod_congr rfl fun j _ => ?_
  rw [block, prod_mul_distrib, prod_const, inv_pow]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  simp [hits, hi]

/-- The size of a divisor expansion weighted by the modulus of each term. -/
def cost (q : κ → ℕ) (B : Finset κ) (r : ℕ) : ℝ :=
  ∑ a ∈ range (2 * r + 1), ∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)

lemma cost_nonneg (q : κ → ℕ) (B : Finset κ) (r : ℕ) : 0 ≤ cost q B r :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => prod_nonneg fun _ _ => Nat.cast_nonneg _

private lemma geom_le {w : ℝ} (hw : 0 ≤ w) (d : ℕ) :
    (∑ a ∈ range (d+1), w ^ a) ≤ (1 + w) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, pow_succ (1+w), pow_succ w]
    have hpow := pow_le_pow_left₀ hw (show w ≤ 1 + w by linarith) d
    have hh := mul_le_mul_of_nonneg_right hpow hw
    linarith

lemma cost_le {q : κ → ℕ} {B : Finset κ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ p ∈ B, (q p : ℝ) ≤ L) (r : ℕ) :
    cost q B r ≤ (1 + B.card * L) ^ (2 * r) := by
  refine le_trans ?_ (geom_le (w := B.card * L) (by positivity) (2*r))
  refine sum_le_sum fun a _ => ?_
  calc
    _ ≤ ∑ _ ∈ B.powersetCard a, L ^ a := by
      refine sum_le_sum fun T hT => ?_
      obtain ⟨ht, hcard⟩ := mem_powersetCard.mp hT
      rw [← hcard, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => h p (ht hp))
    _ = ((B.card.choose a : ℕ) : ℝ) * L ^ a := by
      rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow B.card a)
        (pow_nonneg hL _)

lemma hits_choose (B : Finset κ) (x : κ → Finset ι) (i : ι) (a : ℕ) :
    ((hits B x i).choose a : ℝ) =
      ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0 := by
  classical
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hits, ← card_powersetCard]
  congr 2
  ext T
  simp only [mem_filter, mem_powersetCard, subset_iff]
  grind

theorem expansion_trunc (q : κ → ℕ) (B : Finset κ) (r : ℕ) (i : ι) :
    Expansion q (fun x => trunc r (hits B x i)) (cost q B r) := by
  classical
  simp only [trunc, hits_choose, cost]
  refine Expansion.sum _ (fun a x => (-1 : ℝ) ^ a *
    ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
  intro a _
  have ht : Expansion q
      (fun x : κ → Finset ι => ∑ T ∈ B.powersetCard a, if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0)
      (∑ T ∈ B.powersetCard a, ∏ p ∈ T, (q p : ℝ)) := by
    refine Expansion.sum _ (fun T x => if ∀ p ∈ T, i ∈ x p then (1 : ℝ) else 0) _ ?_
    intro T _
    refine Expansion.atom T _ ?_ ?_
    · intro x y h
      dsimp only
      have hi : (∀ p ∈ T, i ∈ x p) ↔ ∀ p ∈ T, i ∈ y p :=
        forall_congr' fun p => forall_congr' fun hp => by rw [h p hp]
      simp only [hi]
    · intro x
      split <;> simp
  simpa only [abs_pow, abs_neg, abs_one, one_pow, one_mul] using ht.scale ((-1 : ℝ)^a)

theorem expansion_block {q : κ → ℕ} (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Expansion q (block q B r S) ((density q B ^ S.card)⁻¹ * cost q B r ^ S.card) := by
  have he := Expansion.prod (q := q) (fun p => (show 1 ≤ 2 by decide).trans (hq p)) S
    (fun i x => trunc r (hits B x i)) (fun _ => cost q B r)
    (fun i _ => expansion_trunc q B r i)
  have hp := density_pos hq B
  unfold block
  simpa only [prod_const, abs_of_pos (show 0 < (density q B ^ S.card)⁻¹ by positivity)]
    using he.scale ((density q B ^ S.card)⁻¹)

end Chowla.Sieve
