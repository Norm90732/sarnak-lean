module

public import Chowla.Entropy.Rows
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Counting the output words of a selected set

A public value and one letter for each retained row suffice to specify the
entire output word. This bound does not depend on the number of samples.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

variable {B D Ω V : Type*} [Fintype B] [Fintype D] [Fintype Ω] [Fintype V]
  [DecidableEq D] {M : B → D → Type*}
  [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]

/-- A record consists of a public label and the messages in S. -/
abbrev Record (M : B → D → Type*) (S : Finset D) := Σ b, ∀ d : S, M b d

omit [Fintype D] in
theorem record_card_le (M : B → D → Type*) [∀ b d, Fintype (M b d)]
    (c : D → ℝ) (S : Finset D)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d)) :
    (Fintype.card (Record M S) : ℝ) ≤ Fintype.card B * Real.exp (∑ d ∈ S, c d) := by
  classical
  unfold Record
  rw [Fintype.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _b : B, Real.exp (∑ d ∈ S, c d) := by
      refine sum_le_sum fun b _ => ?_
      rw [Fintype.card_pi, Nat.cast_prod, Real.exp_sum]
      have he : (∏ d : S, Real.exp (c d)) = ∏ d ∈ S, Real.exp (c d) :=
        prod_attach S (fun d => Real.exp (c d))
      rw [← he]
      exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun d _ => hcard b d)
    _ = _ := by simp

/-- A deterministic finite dictionary for the output words. -/
def dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ) (A : ∀ b d, Ω → M b d)
    (f : ∀ b, V → ∀ d, M b d → ℝ) (S : Finset D) : Finset (V → ℝ) := by
  classical
  exact univ.image (fun r : Record M S => decodeRows p w A f S r.1 r.2)

variable {p : B → Ω → ℝ} {w : B → V → D → ℝ}
  {A : ∀ b d, Ω → M b d} {f : ∀ b, V → ∀ d, M b d → ℝ}

theorem decoded_mem_dictionary (p : B → Ω → ℝ) (w : B → V → D → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, V → ∀ d, M b d → ℝ)
    (S : Finset D) (b : B) (i : Ω) :
    (fun v => decoded p w A f S b v i) ∈ dictionary p w A f S := by
  classical
  exact mem_image.mpr ⟨⟨b, selected (A b) S i⟩, mem_univ _, rfl⟩

theorem abs_le_one_of_mem_dictionary (hp : ∀ b i, 0 ≤ p b i)
    (hw : ∀ b v d, 0 ≤ w b v d) (hf : ∀ b v d x, |f b v d x| ≤ 1)
    {S : Finset D} {a : V → ℝ} (ha : a ∈ dictionary p w A f S) (v : V) : |a v| ≤ 1 := by
  classical
  obtain ⟨r, _, rfl⟩ := mem_image.mp ha
  exact decodeRows_abs_le_one hp hw A hf S r.1 r.2 v

theorem dictionary_card_le {c : D → ℝ} {θ : ℝ} {S : Finset D}
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (c d))
    (hcost : (∑ d ∈ S, c d) ≤ θ * ∑ d, c d) :
    ((dictionary p w A f S).card : ℝ) ≤ Fintype.card B * Real.exp (θ * ∑ d, c d) := by
  classical
  have h : (dictionary p w A f S).card ≤ Fintype.card (Record M S) := by
    unfold dictionary
    exact card_image_le.trans_eq card_univ
  exact (Nat.cast_le.mpr h).trans ((record_card_le M c S hcard).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcost) (Nat.cast_nonneg _)))

end Chowla.Entropy
