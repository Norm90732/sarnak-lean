module

public import Chowla.Sieve.Bonferroni
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From cylinder discrepancy to divisor polynomials

A cylinder of modulus Q uses only the coordinates indexed by the
prime divisors of Q. Its discrepancy is at most δ Q. A finite sum
of products of these tests inherits this bound with an explicit
cost obtained by addition and multiplication of moduli. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

variable {κ V : Type*}

/-- The test only reads the indicated coordinates. -/
def Reads (S : Finset κ) (f : (κ → V) → ℝ) : Prop :=
  ∀ x y, (∀ p ∈ S, x p = y p) → f x = f y

/-- A proof of a finite expansion costing at most c. -/
inductive Expansion (q : κ → ℕ) : ((κ → V) → ℝ) → ℝ → Prop
  | atom (S : Finset κ) (f : (κ → V) → ℝ)
      (hdep : Reads S f) (hbd : ∀ x, |f x| ≤ 1) :
      Expansion q f (∏ p ∈ S, (q p : ℝ))
  | add {f g : (κ → V) → ℝ} {a b : ℝ}
      (hf : Expansion q f a) (hg : Expansion q g b) :
      Expansion q (fun x => f x + g x) (a + b)
  | scale (b : ℝ) {f : (κ → V) → ℝ} {a : ℝ} (hf : Expansion q f a) :
      Expansion q (fun x => b * f x) (|b| * a)
  | mono {f : (κ → V) → ℝ} {a b : ℝ} (hf : Expansion q f a) (hle : a ≤ b) :
      Expansion q f b

namespace Expansion
variable {q : κ → ℕ} {f g : (κ → V) → ℝ} {a b : ℝ}

lemma nonneg (hf : Expansion q f a) : 0 ≤ a := by
  induction hf with
  | atom S f hdep hbd => exact prod_nonneg (fun _ _ => Nat.cast_nonneg _)
  | add _ _ ih jh => exact add_nonneg ih jh
  | scale _ _ ih => exact mul_nonneg (abs_nonneg _) ih
  | mono _ h ih => exact ih.trans h

lemma one (q : κ → ℕ) : Expansion q (fun _ : κ → V => (1 : ℝ)) 1 := by
  simpa using atom (q := q) ∅ (fun _ : κ → V => (1 : ℝ))
    (fun _ _ _ => rfl) (by simp)

lemma zero (q : κ → ℕ) : Expansion q (fun _ : κ → V => (0 : ℝ)) 0 := by
  simpa using scale (0 : ℝ) (one (V := V) q)

lemma mul_atom (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a)
    (S : Finset κ) (hdep : Reads S g) (hbd : ∀ x, |g x| ≤ 1) :
    Expansion q (fun x => f x * g x) (a * ∏ p ∈ S, (q p : ℝ)) := by
  classical
  induction hf with
  | atom T f hdep' hbd' =>
    refine (atom (q := q) (T ∪ S) (fun x => f x * g x) ?_ ?_).mono ?_
    · intro x y h
      dsimp only
      rw [hdep' x y (fun i hi => h i (mem_union_left S hi)),
        hdep x y (fun i hi => h i (mem_union_right T hi))]
    · intro x
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hbd' x)).trans (hbd x)
    · rw [← prod_union_inter]
      exact le_mul_of_one_le_right (prod_nonneg fun _ _ => Nat.cast_nonneg _)
        (one_le_prod₀ fun i _ => by exact_mod_cast hq i)
  | add _ _ ih jh =>
    simpa only [add_mul] using ih.add jh
  | scale b _ ih =>
    simpa only [mul_assoc] using ih.scale b
  | mono _ h ih =>
    exact ih.mono (mul_le_mul_of_nonneg_right h (prod_nonneg fun _ _ => Nat.cast_nonneg _))

lemma mul (hq : ∀ p, 1 ≤ q p) (hf : Expansion q f a) (hg : Expansion q g b) :
    Expansion q (fun x => f x * g x) (a * b) := by
  induction hg with
  | atom S g hdep hbd => exact hf.mul_atom hq S hdep hbd
  | add _ _ ih jh => simpa only [mul_add] using ih.add jh
  | scale b _ ih => simpa only [mul_left_comm b, mul_left_comm |b|] using ih.scale b
  | mono _ h ih => exact ih.mono (mul_le_mul_of_nonneg_left h hf.nonneg)

lemma sum {ι : Type*} (S : Finset ι) (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∑ i ∈ S, f i x) (∑ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zero (V := V) q
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma prod {ι : Type*} (hq : ∀ p, 1 ≤ q p) (S : Finset ι)
    (f : ι → (κ → V) → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Expansion q (f i) (a i)) :
    Expansion q (fun x => ∏ i ∈ S, f i x) (∏ i ∈ S, a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one (V := V) q
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact mul hq (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Comparison by testing the two linear functionals on cylinders. -/
lemma compare (hf : Expansion q f a) (A B : ((κ → V) → ℝ) → ℝ)
    (hA : ∀ f g, A (fun x => f x + g x) = A f + A g)
    (hB : ∀ f g, B (fun x => f x + g x) = B f + B g)
    (mA : ∀ (c : ℝ) f, A (fun x => c * f x) = c * A f)
    (mB : ∀ (c : ℝ) f, B (fun x => c * f x) = c * B f)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ S f, Reads S f → (∀ x, |f x| ≤ 1) →
      |A f - B f| ≤ δ * ∏ p ∈ S, (q p : ℝ)) :
    |A f - B f| ≤ δ * a := by
  induction hf with
  | atom S f hdep hbd => exact h S f hdep hbd
  | add hf hg ih jh =>
    rw [hA, hB, add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add ih jh)
  | scale c hf ih =>
    rw [mA, mB, ← mul_sub, abs_mul, mul_left_comm δ]
    exact mul_le_mul_of_nonneg_left ih (abs_nonneg _)
  | mono hf hle ih => exact ih.trans (mul_le_mul_of_nonneg_left hle hδ)

end Expansion
end Chowla.Sieve
