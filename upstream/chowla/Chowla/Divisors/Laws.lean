module

public import Chowla.Divisors.Basic
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- Forward translation invariance implies the same identity for integer shifts
if one supplies a bounded observation on all of ℤ. -/
lemma I_translate (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) (a : ℤ) :
    I u b (fun _ n => F ((n:ℤ)+a)) = I u b (fun _ n => F n) := by
  let f : Obs := fun _ n => F ((n:ℤ)+a)
  let g : Obs := fun _ n => F n
  have hf : Bdd f := ⟨C, fun _ _ => hF _⟩
  have hg : Bdd g := ⟨C, fun _ _ => hF _⟩
  change I u b f = I u b g
  rw [← I_shift u b hf (-a).toNat, ← I_shift u b hg a.toNat]
  apply I_congr
  intro X n _ _
  unfold f g
  congr 1
  omega

/-- Push the integer shift onto the residue condition. -/
lemma I_progression (u : Cut) (b : ℕ) {F : ℤ → ℝ} {C : ℝ}
    (hF : ∀ x, |F x| ≤ C) {d : ℕ} (hd : 0 < d) (a : ℤ) :
    I u b (fun _ n => F ((d:ℤ)*n+a)) =
      I u (d*b) (fun _ n => if (d:ℤ) ∣ (n:ℤ)-a then F n else 0) := by
  have hc : 0 ≤ C := (abs_nonneg _).trans (hF 0)
  let g : ℤ → ℝ := fun z => if (d:ℤ) ∣ z-a then F z else 0
  have hg : ∀ z, |g z| ≤ C := by
    intro z
    unfold g
    split
    · exact hF z
    · simpa using hc
  rw [← I_translate u (d*b) hg a]
  simp only [g, add_sub_cancel_right, Int.natCast_dvd_natCast]
  rw [I_dilate u b (fun _ n => F ((n:ℤ)+a)) hd]
  simp only [Int.natCast_mul]

lemma I_mono_time (u : Cut) {a b : ℕ} (hab : a ≤ b) {f : Obs}
    (hf : Bdd f) (h : ∀ X n, 0 ≤ f X n) : I u a f ≤ I u b f := by
  rw [← I_restrict u hab f]
  obtain ⟨C,hC⟩ := hf
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine I_mono u b ⟨C, fun X n => ?_⟩ ⟨C,hC⟩ (fun X n => ?_)
  · dsimp only
    split
    · exact hC _ _
    · simpa using hc
  · split
    · exact le_rfl
    · exact h _ _

lemma w_eq_card (A : Finset ℕ) (z : ℤ) :
    w A z = ((A.filter (fun p : ℕ => (p:ℤ) ∣ z)).card:ℝ) := by
  simp [w]

lemma I_affine_eq (u : Cut) (b : ℕ) (A : Finset ℕ) {d : ℕ}
    (ha : ∀ p ∈ A, p.Prime) (hd : ∀ p ∈ A, ¬p ∣ d)
    (F : ℝ → ℝ) (C : ℝ) (hF : ∀ z : ℤ, |F (w A z)| ≤ C) (a : ℤ) :
    I u b (fun _ n => F (w A ((d:ℤ)*n+a))) = I u b (fun _ n => F (w A n)) := by
  have hc : Nat.Coprime d (∏ p ∈ A, p) :=
    Nat.Coprime.prod_right (t := A) (s := fun p => p) fun p hp =>
      ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).symm
  obtain ⟨x,y,hxy⟩ := hc.isCoprime
  rw [← I_translate u b (F := fun z => F (w A z)) hF (x*a)]
  apply I_congr
  intro X n _ _
  apply congrArg F
  apply sum_congr rfl
  intro p hp
  have hpa : (p : ℤ) ∣ (↑(∏ p ∈ A, p) : ℤ) :=
    Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun q => q) hp)
  have hdiv : (p:ℤ) ∣ (d:ℤ)*n+a - d*((n:ℤ)+x*a) := by
    have he : (d:ℤ)*n+a - d*((n:ℤ)+x*a) = y*(↑(∏ p ∈ A, p):ℤ)*a := by
      linear_combination -a*hxy
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpa y) a
  have hp' := ((ha p hp).coprime_iff_not_dvd.mpr (hd p hp)).isCoprime
  have hdvd : (p:ℤ) ∣ (d:ℤ)*n+a ↔ (p:ℤ) ∣ (n:ℤ)+x*a :=
    (Int.modEq_iff_dvd.mpr hdiv).symm.dvd_iff.trans
      ⟨hp'.dvd_of_dvd_mul_left, fun h => dvd_mul_of_dvd_right h d⟩
  simp only [hdvd]

end Chowla.Divisors
