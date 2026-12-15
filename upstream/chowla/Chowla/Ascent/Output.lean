module

public import Chowla.Ascent.Packet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Extracting the next ordinary code from the finite decoder -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H N : ℕ} (u : Cut) (t : ℕ)
  (w : Weight) (b : ι → Bin) (a : Code H)

theorem choice_card : Fintype.card (Fixed.Choice b) ≤ ⌊Fixed.X b⌋₊ := by
  apply Nat.le_floor
  rw [Fintype.card_pi, Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _)
  intro i _
  rw [(b i).card]
  exact (div_le_one (b i).x_pos).mp (b i).mass_le_one

/-- Normalized loss of a word determined by the packet labels. -/
theorem output_eq (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (Z : Public w b → Fin N → Private b a → ℝ) (a' : Code N)
    (ha : ∀ X n v, a'.read X n v = Z (label w b a X n).1 v (label w b a X n).2)
    {f : Obs} (hf : UnitBound f) :
    Ordinary.singleRisk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
      (fun v X n => f X (n+v)) Z = err u t f (w.extend hs hc).W a' := by
  have h := blockLoss_bdd a' hf.bdd (w.extend hs hc).bdd
  rw [err, div_eq_mul_inv, ← I_mul_const u t h]
  apply I_congr
  intro X n _ _
  simp only [mass w b a hs, ha, blockLoss, mul_sum, sum_mul]
  refine sum_congr rfl fun v _ => ?_
  simp only [Weight.extend]
  rw [mul_inv]
  ring

omit [DecidableEq ι] in
theorem cost_le {M d : ℕ} (a' : Code N) (hM : 0 < M) {C θ : ℝ}
    (hC : 0 ≤ C) (hθ : 0 ≤ θ) (hd : d ≤ ⌊Fixed.X b⌋₊)
    (h : (a'.book.card : ℝ) ≤ M * Real.exp (θ * (d * C))) :
    a'.cost ≤ Real.log (2 * (M:ℝ)) + θ * ⌊Fixed.X b⌋₊ * C := by
  have ha : (0:ℝ) < a'.book.card := by exact_mod_cast a'.card_pos
  rw [Code.cost, Real.log_le_iff_le_exp (by positivity), Real.exp_add,
    Real.exp_log (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_left h (by positivity)) ?_
  rw [← mul_assoc, mul_assoc θ]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) hC) hθ)) (by positivity)

open scoped Classical

theorem extract (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {C θ β J : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (h : Ordinary.StageOutput u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
      (weights w b N) (messages w b a) (read w b a hsize) C θ β J) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * ⌊Fixed.X b⌋₊ * C ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √β + √(√(8 * J)) := by
  obtain ⟨S, _, hbound, hcost, he⟩ := h
  let p := Ordinary.labelMass u t (fun _ _ => (t:ℝ)⁻¹) (label w b a)
  let Z := decoded p (weights w b N) (messages w b a) (read w b a hsize) S
  let a' : Code N := {
    book := dictionary p (weights w b N) (messages w b a) (read w b a hsize) S
    read := fun X n v => Z (label w b a X n).1 v (label w b a X n).2
    mem := fun X n => decoded_mem_dictionary p _ _ _ _ _ _
    bound := hbound }
  refine ⟨a', cost_le b a' (Nat.mul_pos w.pos (Fixed.q_pos _)) hC hθ (choice_card b) ?_, ?_⟩
  · rw [show Fintype.card (Public w b) = _ from Fintype.card_fin _] at hcost
    exact hcost
  intro f hf
  rw [← output_eq u t w b a hs hc Z a' (fun _ _ _ => rfl) hf]
  exact he (fun v X n => f X (n+v)) (fun v => hf.bdd.comp (· + v.val))

end Chowla.Ascent.Packet
