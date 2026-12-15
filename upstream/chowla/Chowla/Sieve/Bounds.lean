module

public import Chowla.Sieve.Independent
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Quantitative moments of the sieve

All constants are explicit. The comparison theorem takes as input a
cylinder discrepancy between the true sample and a residue experiment.
It allows one common cutoff independent of the tested cylinder. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι Ω J Δ : Type*} [DecidableEq ι] [Fintype Ω] [Nonempty Ω]

/-- Error for one block and t distinct forms. -/
def blockError (q : κ → ℕ) (B : Finset κ) (r t : ℕ) : ℝ :=
  (density q B ^ t)⁻¹ *
    ((∏ p ∈ B, (1 + (4 : ℝ)^t * (t * (q p : ℝ)⁻¹))) / 2 ^ (2 * r) +
      ∑ p ∈ B, (t : ℝ)^2 * ((q p : ℝ)⁻¹)^2)

variable {q : κ → ℕ} {S : Finset ι} {X : Ω → κ → Finset ι}

lemma ResidueLaw.no_hit (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p) (B : Finset κ) :
    |(𝔼 x, ∏ p ∈ B, miss S (X x p)) - density q B ^ S.card| ≤
      ∑ p ∈ B, (S.card : ℝ)^2 * ((q p : ℝ)⁻¹)^2 := by
  have hu (p : κ) : (q p : ℝ)⁻¹ ≤ 1 :=
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast show 1 < q p from hq p)).le
  rw [hX.indep.coord_prod B (fun _ => miss S), density, ← prod_pow]
  refine prod_diff_le_sum B _ _ _ ?_ ?_ ?_
  · intro p
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro x _
    unfold miss
    split <;> simp
  · intro p
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (hu p)) _)]
    exact pow_le_one₀ (sub_nonneg.mpr (hu p)) (sub_le_self _ (by positivity))
  · intro p
    exact miss_error (X := fun x => X x p) (by positivity) (hu p)
      (hX.single p) (hX.pair p)

lemma ResidueLaw.moment (hX : ResidueLaw q S X) (B : Finset κ) :
    (𝔼 x, (4 : ℝ) ^ (∑ i ∈ S, hits B (X x) i)) ≤
      ∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹)) := by
  simp only [total_hits, ← prod_pow_eq_pow_sum]
  rw [hX.indep.coord_prod B (fun _ A => (4 : ℝ) ^ number S A)]
  exact prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by positivity)
    fun p _ => exponential_moment (X := fun x => X x p) (hX.single p)

lemma ResidueLaw.truncation (hX : ResidueLaw q S X) (B : Finset κ) (r : ℕ) :
    |(𝔼 x, ∏ i ∈ S, trunc r (hits B (X x) i)) - (𝔼 x, ∏ p ∈ B, miss S (X x p))| ≤
      (∏ p ∈ B, (1 + (4 : ℝ)^S.card * (S.card * (q p : ℝ)⁻¹))) / 2 ^ (2*r) := by
  rw [← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (hX.moment B) (by positivity : 0 ≤ (2 : ℝ)^(2*r)))
  rw [div_eq_mul_inv, expect_mul]
  refine expect_le_expect fun x _ => ?_
  rw [← no_hit_prod, ← div_eq_mul_inv]
  exact trunc_prod_error S (hits B (X x)) r

theorem ResidueLaw.error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : Finset κ) (r : ℕ) :
    |(𝔼 x, block q B r S (X x)) - 1| ≤ blockError q B r S.card := by
  have hd : 0 < density q B ^ S.card := pow_pos (density_pos hq B) _
  simp only [block, blockError]
  conv_lhs => rw [← mul_expect, ← inv_mul_cancel₀ hd.ne', ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hd)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hd).le
  exact (abs_sub_le _ _ _).trans (add_le_add (hX.truncation B r) (hX.no_hit hq B))

variable [Fintype J]

/-- Error coming from the independent residue model. -/
def modelError (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  (∏ j, (1 + blockError q (B j) (r j) t)) - 1

/-- Sum of the absolute coefficients of the expansion weighted by modulus. -/
def expansionCost (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ) (t : ℕ) : ℝ :=
  ∏ j, (density q (B j) ^ t)⁻¹ * cost q (B j) (r j) ^ t

theorem ResidueLaw.mixed_error (hX : ResidueLaw q S X) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j)) :
    |(𝔼 x, ∏ j, block q (B j) (r j) S (X x)) - 1| ≤ modelError q B r S.card := by
  rw [hX.indep.prod univ B (fun j => block q (B j) (r j) S) hdis
    (fun j => block_reads q (B j) (r j) S)]
  exact prod_diff_one univ _ _ (fun j => hX.error hq (B j) (r j))

variable [Fintype Δ]

/-- A weighted observation of the actual divisibility table agrees
with the ideal model on every cylinder, to error δ times the modulus. -/
def Discrepancy (q : κ → ℕ) (Y : Δ → κ → Finset ι) (w : Δ → ℝ)
    (X : Δ → Ω → κ → Finset ι) (δ : ℝ) : Prop :=
  ∀ T f, Reads T f → (∀ x, |f x| ≤ 1) →
    |(𝔼 y, w y * f (Y y)) - (𝔼 y, w y * (𝔼 x, f (X y x)))| ≤
      δ * ∏ p ∈ T, (q p : ℝ)

theorem mixed_moment {X : Δ → Ω → κ → Finset ι} (hX : ∀ y, ResidueLaw q S (X y)) (hq : ∀ p, 2 ≤ q p)
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (n : Δ → ι → ℕ) (w : Δ → ℝ) (hw : ∀ y, |w y| ≤ 1) {δ : ℝ} (hδ : 0 ≤ δ)
    [Nonempty Δ] (h : Discrepancy q (fun y p => S.filter fun i => q p ∣ n y i) w X δ) :
    |(𝔼 y, w y * ∏ i ∈ S, majorant q B r (n y i)) - (𝔼 y, w y)| ≤
      δ * expansionCost q B r S.card + modelError q B r S.card := by
  let Y : Δ → κ → Finset ι := fun y p => S.filter fun i => q p ∣ n y i
  let A : ((κ → Finset ι) → ℝ) → ℝ := fun f => 𝔼 y, w y * f (Y y)
  let C : ((κ → Finset ι) → ℝ) → ℝ := fun f => (𝔼 y, w y * (𝔼 x, f (X y x)))
  let F : (κ → Finset ι) → ℝ := fun x => ∏ j, block q (B j) (r j) S x
  have hex : Expansion q F (expansionCost q B r S.card) :=
    Expansion.prod (fun p => (show 1 ≤ 2 by decide).trans (hq p)) univ
      (fun j => block q (B j) (r j) S) _ (fun j _ => expansion_block hq _ _ _)
  have hcomp : |A F - C F| ≤ δ * expansionCost q B r S.card := by
    apply hex.compare A C _ _ _ _ hδ h
    · intro f g
      simp only [A, mul_add, expect_add_distrib]
    · intro f g
      simp only [C, expect_add_distrib, mul_add]
    · intro c f
      simp only [A, mul_left_comm _ c, mul_expect]
    · intro c f
      simp only [C, ← mul_expect, mul_left_comm _ c]
  have hid : |C F - (𝔼 y, w y)| ≤ modelError q B r S.card := by
    unfold C
    rw [← expect_sub_distrib]
    refine (abs_expect_le _ _).trans (expect_le univ_nonempty ?_)
    intro y _
    rw [← mul_sub_one, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hw y)).trans
      ((hX y).mixed_error hq B r hdis)
  simp only [prod_majorant_eq]
  exact (abs_sub_le _ (C F) _).trans (add_le_add hcomp hid)

end Chowla.Sieve
