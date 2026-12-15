module

public import Chowla.Sieve.Local
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite independence over distinct prime moduli -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω V J : Type*} [Fintype Ω] [Nonempty Ω]

/-- Independence of arbitrary functions on disjoint blocks of primes. -/
def Independent (X : Ω → κ → V) : Prop :=
  ∀ (S T : Finset κ), Disjoint S T → ∀ (f g : (κ → V) → ℝ), Reads S f → Reads T g →
    (𝔼 x, f (X x) * g (X x)) = (𝔼 x, f (X x)) * (𝔼 x, g (X x))

lemma Independent.prod {X : Ω → κ → V} (hX : Independent X)
    (S : Finset J) (B : J → Finset κ) (f : J → (κ → V) → ℝ)
    (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hf : ∀ i, Reads (B i) (f i)) :
    (𝔼 x, ∏ i ∈ S, f i (X x)) = ∏ i ∈ S, 𝔼 x, f i (X x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hd : Disjoint (B i) (S.biUnion B) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      obtain ⟨j, hj, hjp⟩ := mem_biUnion.mp hp'
      exact disjoint_left.mp (hdis i j fun h => hi (h.symm ▸ hj)) hp hjp
    have hr : Reads (S.biUnion B) (fun x => ∏ j ∈ S, f j x) :=
      fun x y h => prod_congr rfl fun j hj =>
        hf j x y fun p hp => h p (mem_biUnion.mpr ⟨j, hj, hp⟩)
    simp only [prod_insert hi]
    exact (hX _ _ hd _ _ (hf i) hr).trans (congrArg ((𝔼 x, f i (X x)) * ·) ih)

lemma Independent.coord_prod {X : Ω → κ → V} (hX : Independent X)
    (B : Finset κ) (f : κ → V → ℝ) :
    (𝔼 x, ∏ p ∈ B, f p (X x p)) = ∏ p ∈ B, 𝔼 x, f p (X x p) := by
  classical
  exact hX.prod B (fun p => {p}) (fun p y => f p (y p))
    (fun i j hij => by simp [hij]) (fun p x y h => congrArg _ (h p (by simp)))

/-- Unit-size factors allow an additive telescoping error. -/
lemma prod_diff_le_sum (S : Finset J) (f g a : J → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (h : ∀ i, |f i - g i| ≤ a i) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, a i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have hf' : |∏ i ∈ S, f i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun j _ => hf j
    have he (u v x y : ℝ) : u*x-v*y = (u-v)*x + v*(x-y) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hf').trans (h i))
      ((mul_le_of_le_one_left (abs_nonneg _) (hg i)).trans ih)

/-- For factors close to one, the error is multiplicative. -/
lemma prod_diff_one (S : Finset J) (f a : J → ℝ)
    (h : ∀ i, |f i - 1| ≤ a i) :
    |(∏ i ∈ S, f i) - 1| ≤ (∏ i ∈ S, (1 + a i)) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi]
    have hf : |∏ i ∈ S, f i| ≤ ∏ i ∈ S, (1 + a i) := by
      have ht := abs_add_le (∏ i ∈ S, f i - 1) 1
      rw [sub_add_cancel, abs_one] at ht
      linarith
    have he (u x : ℝ) : u*x-1 = (u-1)*x + (x-1) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have ht := mul_le_mul (h i) hf (abs_nonneg _) ((abs_nonneg _).trans (h i))
    linarith

variable [DecidableEq ι]

lemma block_reads (q : κ → ℕ) (B : Finset κ) (r : ℕ) (S : Finset ι) :
    Reads B (block q B r S) := by
  intro x y h
  unfold block
  congr 1
  refine prod_congr rfl fun i hi => ?_
  have he : hits B x i = hits B y i := by
    unfold hits
    rw [filter_congr (show ∀ p ∈ B, i ∈ x p ↔ i ∈ y p from fun p hp => by rw [h p hp])]
  rw [he]

lemma total_hits (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    ∑ i ∈ S, hits B x i = ∑ p ∈ B, number S (x p) := by
  simp only [hits, number, card_filter]
  rw [sum_comm]

lemma no_hit_prod (B : Finset κ) (S : Finset ι) (x : κ → Finset ι) :
    (if ∑ i ∈ S, hits B x i = 0 then (1 : ℝ) else 0) = ∏ p ∈ B, miss S (x p) := by
  rw [total_hits]
  split
  next h =>
    symm
    refine prod_eq_one fun p hp => ?_
    have hz := (single_le_sum (f := fun p => number S (x p)) (fun _ _ => Nat.zero_le _) hp)
    simp [miss, Nat.eq_zero_of_le_zero (hz.trans h.le)]
  next h =>
    obtain ⟨p, hp, hp'⟩ := exists_ne_zero_of_sum_ne_zero h
    symm
    exact prod_eq_zero hp (by simp [miss, hp'])

/-- The first two moments at each prime, and independence over different primes. -/
structure ResidueLaw (q : κ → ℕ) (S : Finset ι) (X : Ω → κ → Finset ι) : Prop where
  indep : Independent X
  single : ∀ p, ∀ i ∈ S, (𝔼 x, hit i (X x p)) = (q p : ℝ)⁻¹
  pair : ∀ p, ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
    (𝔼 x, hit i (X x p) * hit j (X x p)) = ((q p : ℝ)⁻¹) ^ 2

end Chowla.Sieve
