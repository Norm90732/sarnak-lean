module

public import Chowla.Rows.Product
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer sites on a divisibility row -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {N H e p : ℕ}

def sites (N e n : ℕ) : Finset (Fin N) := univ.filter (fun i => e ∣ n+i.val)

@[simp] theorem mem_sites {n : ℕ} {i : Fin N} : i ∈ sites N e n ↔ e ∣ n+i.val := by
  simp [sites]

theorem modEq_sites {n : ℕ} {i j : Fin N} (hi : i ∈ sites N e n) (hj : j ∈ sites N e n) :
    i.val ≡ j.val [MOD e] :=
  Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hi)).trans
    (Nat.modEq_zero_iff_dvd.mpr (mem_sites.mp hj)).symm)

theorem quotient_lt (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : i.val/e < H :=
  (Nat.div_lt_iff_lt_mul he).mpr ((i.isLt.trans_le hn).trans_eq (Nat.mul_comm _ _))

def index (he : 0 < e) (hn : N ≤ e*H) (i : Fin N) : Fin H :=
  ⟨i.val/e, quotient_lt he hn i⟩

theorem injOn_index (he : 0 < e) (hn : N ≤ e*H) (n) :
    Set.InjOn (index he hn) (sites N e n) := by
  intro i hi j hj heq
  apply Fin.ext
  have ha : i.val/e = j.val/e := congrArg Fin.val heq
  have hb : i.val%e = j.val%e := modEq_sites hi hj
  exact (Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div])

theorem card_sites (he : 0 < e) (hn : N ≤ e*H) (n) : (sites N e n).card ≤ H := by
  simpa using card_le_card_of_injOn (t := (univ : Finset (Fin H))) (index he hn)
    (fun i _ => mem_univ _) (injOn_index he hn n)

theorem distinct_sites (hn : N ≤ e*H) (hp : H ≤ p) (hc : e.Coprime p)
    (n j : ℕ) (i : Fin N) (hi : i ∈ sites N e n) (hei : p ∣ i.val+j)
    (k : Fin N) (hk : k ∈ sites N e n) (hek : p ∣ k.val+j) : k = i := by
  have h : k.val ≡ i.val [MOD p] := Nat.ModEq.add_right_cancel' j
    ((Nat.modEq_zero_iff_dvd.mpr hek).trans (Nat.modEq_zero_iff_dvd.mpr hei).symm)
  have hm := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨modEq_sites hk hi, h⟩
  have hl := hn.trans (Nat.mul_le_mul_left e hp)
  exact Fin.ext (hm.eq_of_lt_of_lt (k.isLt.trans_le hl) (i.isLt.trans_le hl))

theorem sites_congr {x y : ℕ} (h : x ≡ y [MOD e]) :
    sites N e x = sites N e y := by
  ext i
  simp only [mem_sites]
  exact (h.add_right i.val).dvd_iff (dvd_refl _)

theorem expect_mark {N : ℕ} (e n : ℕ) (F : Fin N → ℝ) :
    (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * ∑ i ∈ sites N e n, F i := by
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin, sites, sum_filter]
  simp only [Erase.mark, ite_mul, zero_mul]
  rw [div_mul_eq_mul_div, mul_sum]
  simp only [mul_ite, mul_zero]

theorem inv_square_tail (S : Finset ℕ) (hH : 0 < H) (hp : ∀ p ∈ S, H < p) :
    ∑ p ∈ S, 18/(p:ℝ)^2 ≤ 18/(H:ℝ) := by
  induction S using Finset.induction_on_max_value (fun n : ℕ => -(n:ℤ)) generalizing H with
  | empty => simp; positivity
  | insert p S hps hm ih =>
    have hh := hp p (mem_insert_self _ _)
    have hlt (q) (hq : q ∈ S) : p < q := by
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      have := hm q hq
      omega
    rw [sum_insert hps]
    apply le_trans (add_le_add le_rfl (ih (hH.trans hh) hlt))
    have h : (H:ℝ) + 1 ≤ p := by exact_mod_cast hh
    have hp' : (0:ℝ) < p := by exact_mod_cast hH.trans hh
    have hH' : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right h hp'.le]

theorem cost_sites {S : Finset ℕ} (hH : 0 < H) (he : 0 < e) (hn : N ≤ e*H)
    (hp : ∀ p ∈ S, H < p) (n : ℕ) :
    ((sites N e n).card:ℝ) * (∑ p ∈ S, 18/(p:ℝ)^2) ≤ 18 := by
  have hc : ((sites N e n).card:ℝ) ≤ H := by exact_mod_cast card_sites he hn n
  apply le_trans (mul_le_mul hc (inv_square_tail S hH hp) (by positivity) (by positivity))
  rw [mul_div_cancel₀ _ (show (H:ℝ) ≠ 0 by positivity)]

end Chowla.Rows
