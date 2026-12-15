module

public import Chowla.Sieve.Boundary
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Transferring joint moments from a full residue experiment

Every cylinder is tested by moving the starting point by a small
representative of an ideal residue vector. Affine offsets at the ideal
vertices depend on the starting point. This accounts for wraparound
already present in the original cube before it is translated. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
variable {κ ι G H J : Type*} [DecidableEq ι] [AddCommGroup G] [AddCommGroup H]
variable {N Q : ℕ} [NeZero N] [NeZero Q]

/-- Every ideal shift lifts on the tested cylinder with small integer increments. -/
def SmallLifts (q : κ → ℕ) (U : Finset ι) (L : ι → G →+ ZMod N)
    (M : ι → H →+ ZMod Q) (d : ℕ) : Prop :=
  ∀ (T : Finset κ) (y : H), ∃ t : G, ∀ i ∈ U, ∃ a : ℕ, a ≤ d * ∏ p ∈ T, q p ∧
    L i t = a ∧ ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))

variable {q : κ → ℕ} {U S : Finset ι} {L : ι → G →+ ZMod N} {M : ι → H →+ ZMod Q}

/- Discrepancy of the test at one sample, allowing for a possible boundary crossing. -/
omit [NeZero Q] [DecidableEq ι] in
lemma translation_error (A B D : ℕ) (hsub : S ⊆ U) (T : Finset κ)
    (f : (κ → Finset ι) → ℝ) (hf : Reads T f) (hf' : ∀ x, |f x| ≤ 1)
    (x t : G) (y : H) (ht : ∀ i ∈ U, ∃ a : ℕ, a ≤ D ∧ L i t = a ∧
      ∀ p ∈ T, (a : ZMod (q p)) = ((M i y).val : ZMod (q p))) :
    |window U A B L (x+t) * f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) -
      window U A B L x * f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)|
      ≤ 2 * ∑ i ∈ U, boundary N A B D (L i x).val := by
  by_cases h : ∀ i ∈ U, boundary N A B D (L i x).val < 1
  · have hw : window U A B L (x+t) = window U A B L x := by
      have hw' (i) (hi : i ∈ U) : (L i (x+t)).val ∈ Ico A B ↔ (L i x).val ∈ Ico A B := by
        obtain ⟨a, ha, he, _⟩ := ht i hi
        rw [map_add, he]
        exact (safe_add (L i x) ha (h i hi)).2
      unfold window
      simp only [show (∀ i ∈ U, (L i (x+t)).val ∈ Ico A B) ↔ ∀ i ∈ U, (L i x).val ∈ Ico A B
        from forall_congr' fun i => forall_congr' fun hi => hw' i hi]
    have he : f (fun p => S.filter fun i => q p ∣ (L i (x+t)).val) =
        f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val) := by
      apply hf
      intro p hp
      refine filter_congr fun i hi => ?_
      obtain ⟨a, ha, he, hres⟩ := ht i (hsub hi)
      rw [map_add, he, (safe_add (L i x) ha (h i (hsub hi))).1, add_comm (L i x).val,
        ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_add, hres p hp]
    rw [hw, he, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => boundary_nonneg _ _ _ _ _)
  · push Not at h
    obtain ⟨i, hi, h⟩ := h
    have hsum : 1 ≤ ∑ i ∈ U, boundary N A B D (L i x).val :=
      h.trans (single_le_sum (f := fun i => boundary N A B D (L i x).val)
        (fun _ _ => boundary_nonneg _ _ _ _ _) hi)
    have hterm (z : G) (u) : |window U A B L z * f u| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_window_le _ _ _ _ _)).trans (hf' _)
    refine (abs_sub _ _).trans ((add_le_add (hterm _ _) (hterm _ _)).trans ?_)
    linarith

variable [Fintype G] [Fintype H]

omit [NeZero Q] [DecidableEq ι] in
theorem SmallLifts.discrepancy {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i)) (hsub : S ⊆ U) (A B : ℕ) :
    Discrepancy q (fun x p => S.filter fun i => q p ∣ (L i x).val) (window U A B L)
      (fun x y p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
      (6 * U.card * d / (N : ℝ)) := by
  intro T f hf hf'
  let g (x : G) := window U A B L x * f (fun p => S.filter fun i => q p ∣ (L i x).val)
  let k (x : G) (y : H) := window U A B L x *
    f (fun p => S.filter fun i => q p ∣ (M i y).val + (L i x).val)
  let D := d * ∏ p ∈ T, q p
  have hy (y : H) : |(𝔼 x, g x) - (𝔼 x, k x y)| ≤
      6 * U.card * d / (N : ℝ) * ∏ p ∈ T, (q p : ℝ) := by
    obtain ⟨t, ht⟩ := hl T y
    rw [← expect_translate g t, ← expect_sub_distrib]
    refine (abs_expect_le _ _).trans ?_
    calc
      _ ≤ 𝔼 x, 2 * ∑ i ∈ U, boundary N A B D (L i x).val :=
        expect_le_expect fun x _ => translation_error A B D hsub T f hf hf' x t y ht
      _ = 2 * ∑ i ∈ U, 𝔼 x, boundary N A B D (L i x).val := by
        rw [← mul_expect, expect_sum_comm]
      _ ≤ 2 * ∑ _i ∈ U, 3 * ((D : ℝ) / N) := by
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun i hi =>
          boundary_bound A B D (L i) (hs i hi)) (by norm_num)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul]
        simp only [D, Nat.cast_mul, Nat.cast_prod]
        ring
  have hc := (abs_expect_le univ (fun y => (𝔼 x, g x) - (𝔼 x, k x y))).trans
    (expect_le univ_nonempty (fun y _ => hy y))
  rw [expect_sub_distrib, Fintype.expect_const, expect_comm] at hc
  simp only [k, ← mul_expect] at hc
  exact hc

variable [Fintype J]

theorem SmallLifts.mixed {d : ℕ} (hl : SmallLifts q U L M d)
    (hs : ∀ i ∈ U, Function.Surjective (L i))
    (hs' : ∀ i ∈ U, Function.Surjective (M i))
    (hp : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → Function.Surjective ((M i).prod (M j)))
    (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (hd : ∀ p, q p ∣ Q) (hsub : S ⊆ U) (A B : ℕ)
    (bands : J → Finset κ) (r : J → ℕ)
    (hdis : ∀ i j, i ≠ j → Disjoint (bands i) (bands j)) :
    |(𝔼 x, window U A B L x * ∏ i ∈ S, majorant q bands r (L i x).val) -
      (𝔼 x, window U A B L x)| ≤
      6 * U.card * d / (N : ℝ) * expansionCost q bands r S.card +
        modelError q bands r S.card := by
  exact mixed_moment (fun x => residue_law hq hc hd S M (fun i => (L i x).val)
    (fun i hi => hs' i (hsub hi))
    (fun i hi j hj => hp i (hsub hi) j (hsub hj))) hq bands r hdis
    (fun x i => (L i x).val) _ (abs_window_le U A B L) (by positivity)
    (hl.discrepancy hs hsub A B)

end Chowla.Sieve
