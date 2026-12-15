module

public import Chowla.Gram.Sliding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Explicit polynomial room for a pair of bands

One scale R bounds the reciprocal masses, the entropy of the dictionary
and the target saving. Both large and small prime regimes are allowed.
-/

@[expose] public section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {R ρ C : ℝ} {W : Waves} {d : ℕ}
  {D : Finset Word} {b : ℕ → ℝ}

lemma scale_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R)
    (hρ : ρ ≤ 2/R) (hc : C ≤ R) :
    blockPrice d (1/R^8) ρ (R^2) (R^2) 2 C ≤ 16/R := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2/R*2 + R/R^2) := by gcongr
    _ = 12/R + 4/R^2 := by field_simp; ring
    _ ≤ 16/R := by
      field_simp
      linarith

lemma scale_row (hr : 1 ≤ R) (hp : ∀ p ∈ P, Nat.Prime p)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9) :
    RowSize P H (1/R^8) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  apply rowSize_of_reciprocals hp
  intro p hmem
  rw [div_eq_mul_inv _ (mass P)]
  have hn : 0 ≤ mass P := sum_nonneg fun _ _ => by positivity
  refine (mul_le_mul (hl p hmem) hm (inv_nonneg.mpr hn) (by positivity)).trans ?_
  exact le_of_eq (by field_simp)

lemma scale_large (hr : 1 ≤ R) (hH : 3*R^9 ≤ H) (hp : ∀ p ∈ P, H ≤ p) :
    ∀ p ∈ P, 2/(p:ℝ) + 1/((3*H:ℕ):ℝ) ≤ 1/R^9 := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have hh : 0 < (H:ℝ) := lt_of_lt_of_le (by positivity) hH
  intro p hmem
  have hh' : (H:ℝ) ≤ p := by exact_mod_cast hp p hmem
  have h₁ : 2/(p:ℝ) ≤ 2/(H:ℝ) := div_le_div_of_nonneg_left (by norm_num) hh hh'
  have h₂ : 1/((3*H:ℕ):ℝ) ≤ 1/(H:ℝ) := by
    exact one_div_le_one_div_of_le hh (by push_cast; linarith)
  apply (add_le_add h₁ h₂).trans
  rw [← add_div, div_le_div_iff₀ hh (by positivity)]
  linarith

/-- Existence of a bounded dictionary at the required scale. -/
def SmallNet (W : Waves) (H : ℕ) (R : ℝ) : Prop :=
  ∃ D : Finset Word, ∃ ρ, Net W H D ρ ∧ ρ ≤ 1/R ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma SmallNet.products (hn : SmallNet W H R) :
    ∃ D : Finset Word, ∃ ρ, Net (Gram.products W) H D ρ ∧ ρ ≤ 2/R ∧
      Real.log (4 * (D.card:ℝ)) ≤ R := by
  obtain ⟨D,ρ,h,hρ,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := h.products
  refine ⟨E,2*ρ,hn',?_,?_⟩
  · rw [show 2/R = 2*(1/R) by ring]
    exact mul_le_mul_of_nonneg_left hρ (by norm_num)
  · have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
    exact (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard

theorem scale_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hr : 1 ≤ R) (hρ : ρ ≤ 2/R) (hcard : Real.log (4 * (D.card:ℝ)) ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hb₁ : periodMean q (fun y => |b y|) ≤ 2)
    (hb₂ : periodMean q (fun y => (b y)^2) ≤ R) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q) (16/R) := by
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn hh hp hs hq hc hb (by positivity) (scale_row hr hp hm hl)
    (by positivity) (by positivity) ht hb₁ hb₂).mono (scale_price hr hcard hρ le_rfl)

theorem scale_two (hn : SmallNet W H R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(H:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q) :
    HasEnvelope (products W) H (fun n => ((gap P n * gap Q n : ℝ):ℂ))
      (modulus P*modulus Q) (16/R) := by
  obtain ⟨_,_,hn',hρ,hcard⟩ := hn.products
  apply scale_envelope hn' hh hr hρ hcard hp hs hm hl (modulus_pos hq)
    (coprime_moduli hp hq hd) (gap_periodic Q) (pm_gap_abs hq hs')
  exact (pm_gap_sq hq hs').trans (by rwa [one_div])

/-- The harmonic off-diagonal entry, with only size and dictionary inputs. -/
theorem off_diagonal {X : ℝ} (hn : SmallNet W (3*H) R) (hh : 0 < H) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : (mass P)⁻¹ ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/((3*H:ℕ):ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : (mass Q)⁻¹ ≤ R) (hd : Disjoint P Q)
    (hqX : ((modulus P*modulus Q:ℕ):ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X) :
    OffDiagonal W X H P Q (49152/R) := by
  intro a b ha _ h₁ h₂
  have hx := scale_two hn (by positivity) hr hp hs hm hl hq hs' hm' hd
  have hb := hx.aligned hh (Nat.mul_pos (modulus_pos hp) (modulus_pos hq))
    hqX hX (product_window ha b) (product_aligned h₁ h₂)
  exact hb.trans_eq (by ring)

end Chowla.Gram
