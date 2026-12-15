module

public import Chowla.Sieve.Model
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # One prime in the independent residue experiment

A first and a second moment for the number of hits suffice.
No independence between three or more forms is required. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]

def hit (i : ι) (A : Finset ι) : ℝ := if i ∈ A then 1 else 0

def number (S A : Finset ι) : ℕ := (S.filter fun i => i ∈ A).card

def miss (S A : Finset ι) : ℝ := if number S A = 0 then 1 else 0

lemma number_le (S A : Finset ι) : number S A ≤ S.card := card_filter_le _ _

lemma number_eq (S A : Finset ι) : (number S A : ℝ) = ∑ i ∈ S, hit i A := by
  unfold number hit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

lemma number_insert {i : ι} {S : Finset ι} (hi : i ∉ S) (A : Finset ι) :
    (number (insert i S) A : ℝ) = hit i A + number S A := by
  rw [number_eq, sum_insert hi, number_eq]

lemma hit_sq (i : ι) (A : Finset ι) : hit i A ^ 2 = hit i A := by
  unfold hit
  split <;> simp

lemma miss_bounds (S A : Finset ι) :
    1 - (number S A : ℝ) ≤ miss S A ∧
    miss S A ≤ 1 - (number S A : ℝ) + number S A * ((number S A : ℝ) - 1) := by
  unfold miss
  cases number S A with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.cast_succ]
    constructor
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · nlinarith [sq_nonneg (n : ℝ)]

lemma bernoulli_bounds {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (n : ℕ) :
    1 - n * u ≤ (1-u)^n ∧ (1-u)^n ≤ 1 - n * u + (n : ℝ)^2 * u^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ]
    have h := sub_nonneg.mpr hu'
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right ih.1 h, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
        (sq_nonneg u)]
    · have hn := Nat.cast_nonneg (α := ℝ) n
      nlinarith [mul_le_mul_of_nonneg_right ih.2 h,
        mul_nonneg (sq_nonneg (n : ℝ)) (pow_nonneg hu 3), mul_nonneg hn (sq_nonneg u),
        sq_nonneg u]

section
variable {S : Finset ι} {X : Ω → Finset ι} {u : ℝ}

lemma expect_number (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (number S (X x) : ℝ)) = S.card * u := by
  simp only [number_eq]
  rw [expect_sum_comm]
  exact (sum_congr rfl h1).trans (by rw [sum_const, nsmul_eq_mul])

lemma expect_number_pairs (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    (𝔼 x, (number S (X x) : ℝ) * ((number S (X x) : ℝ) - 1)) =
      S.card * ((S.card : ℝ) - 1) * u ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [number]
  | @insert i S hi ih =>
    have hp : (𝔼 x, hit i (X x) * (number S (X x) : ℝ)) = S.card * u ^ 2 := by
      simp only [number_eq, mul_sum]
      rw [expect_sum_comm]
      have hij : ∀ j ∈ S, (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2 :=
        fun j hj => h2 i (mem_insert_self _ _) j (mem_insert_of_mem hj)
          (fun h => hi (h.symm ▸ hj))
      rw [sum_congr rfl hij, sum_const, nsmul_eq_mul]
    have he (x : Ω) :
        (number (insert i S) (X x) : ℝ) * ((number (insert i S) (X x) : ℝ) - 1) =
        number S (X x) * ((number S (X x) : ℝ) - 1) +
          2 * (hit i (X x) * number S (X x)) := by
      rw [number_insert hi]
      nlinarith [hit_sq i (X x)]
    simp only [he]
    rw [expect_add_distrib, ← mul_expect, hp, ih, card_insert_of_notMem hi, Nat.cast_succ]
    · ring
    · exact fun j hj k hk => h2 j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)

variable [Nonempty Ω]

theorem miss_error (hu : 0 ≤ u) (hu' : u ≤ 1) (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u)
    (h2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (𝔼 x, hit i (X x) * hit j (X x)) = u ^ 2) :
    |(𝔼 x, miss S (X x)) - (1-u)^S.card| ≤ (S.card : ℝ)^2 * u^2 := by
  have hle := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).1
  have hge := expect_le_expect (s := univ) fun x _ => (miss_bounds S (X x)).2
  rw [expect_sub_distrib, Fintype.expect_const, expect_number h1] at hle
  rw [expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    expect_number h1, expect_number_pairs h2] at hge
  obtain ⟨hl, hr⟩ := bernoulli_bounds hu hu' S.card
  rw [abs_le]
  constructor
  · linarith
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (sq_nonneg u)]

theorem exponential_moment (h1 : ∀ i ∈ S, (𝔼 x, hit i (X x)) = u) :
    (𝔼 x, (4 : ℝ) ^ number S (X x)) ≤ 1 + 4 ^ S.card * (S.card * u) := by
  rw [← expect_number h1, mul_expect, ← Fintype.expect_const (ι := Ω) (1 : ℝ),
    ← expect_add_distrib]
  refine expect_le_expect fun x _ => ?_
  by_cases h : number S (X x) = 0
  · simp [h]
  have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (number_le S (X x))
  have hn : (1 : ℝ) ≤ number S (X x) := by exact_mod_cast Nat.pos_of_ne_zero h
  exact hpow.trans ((le_mul_of_one_le_right (by positivity) hn).trans
    (le_add_of_nonneg_left zero_le_one))

end
end Chowla.Sieve
