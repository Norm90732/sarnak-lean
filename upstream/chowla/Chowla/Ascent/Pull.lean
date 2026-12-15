module

public import Chowla.Ascent.Dilate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Pulling an upper row to the shorter block -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

variable {H N d D : ℕ} {W : ℕ → ℝ} {f : Obs}

/-- Loss on a single row with the divisibility mark included. -/
def rowLoss (hd : 0 < d) (hsize : N ≤ d*H)
    (W : ℕ → ℝ) (a : Code H) (f : Obs) : Obs :=
  fun X n => ∑ v : Fin N, W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2

theorem rowLoss_bdd (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : Bdd (fun _ n => W n)) (a : Code H) (hf : Bdd f) :
    Bdd (rowLoss hd hsize W a f) :=
  bdd_sum univ (fun v : Fin N => fun X n => W (n+v) * mark d (n+v) *
    (f X (n+v) - L d * a.read X (base d n) (index hd hsize v))^2)
    (fun v _ => ((hw.comp (·+v.val)).mul (bdd_mark d v.val)).mul
      (((hf.comp (·+v.val)).sub ((bdd_const _).mul
        ((a.bdd (index hd hsize v)).comp (base d)))).sq))

theorem rowLoss_le (hd : 0 < d) (hsize : N ≤ d*H)
    (hw : ∀ z, 0 ≤ W z) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (f : Obs) (X n : ℕ) (hn : 0 < n) :
    rowLoss hd hsize W a f X n ≤ d * blockLoss (pull d f) W a X (base d n) := by
  rw [rowLoss, blockLoss, mul_sum]
  refine sum_hits_le hd hn hsize _ _ (fun v h => ?_) (fun v h => ?_) (fun i => ?_)
  · simp [mark, h]
  · have he : n+v.val = d*(base d n + (index hd hsize v).val) := hit_position hd hn h
    have hs (x y : ℝ) : (x - L d * y)^2 = (L d * x - y)^2 := by
      rw [← show L d * (L d * x - y) = x - L d*y by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul], mul_pow, L_sq hd, one_mul]
    have hm : mark d (n+v.val) = d := ite_eq_left h
    simp only [hm]
    simp only [he, hinv, pull, hs]
    ring
  · exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hw _) (sq_nonneg _))

theorem I_rowLoss (u : Cut) (t : ℕ) (hd : 0 < d) (hD : D ≤ d)
    (hsize : N ≤ d*H) (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n))
    (hinv : ∀ z, W (d*z) = W z) (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) ≤
      (d:ℝ)^2 * I u t (blockLoss (pull d f) W a) := by
  have hF := blockLoss_bdd a (pull_unit d hf).bdd hb
  have hG := hF.comp (base d)
  have hbd := (bdd_const (d:ℝ)).mul hG
  refine le_trans (I_le u (D*t) (rowLoss_bdd hd hsize hb a hf.bdd)
    hbd (fun X n hn _ => rowLoss_le hd hsize hw hinv a f X n hn)) ?_
  refine le_trans (I_prefix u (Nat.mul_le_mul_right t hD) hbd fun X n =>
    mul_nonneg (Nat.cast_nonneg _) (blockLoss_nonneg a _ hw X (base d n))) ?_
  rw [I_const_mul u _ _ hG, I_base u t hd hF, sq, mul_assoc]

theorem norm_rowLoss (u : Cut) {t : ℕ}
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hd : 0 < d) (hDd : D ≤ d)
    (hsize : D*H ≤ d*H) {K : ℝ} (hk : (d:ℝ) ≤ K*D)
    (hw : ∀ z, 0 ≤ W z) (hb : Bdd (fun _ n => W n)) (hinv : ∀ z, W (d*z) = W z)
    (a : Code H) (hf : UnitBound f) :
    I u (D*t) (rowLoss hd hsize W a f) / ((↑(D*t) : ℝ)*↑(D*H)) ≤
      K^2 * err u t (pull d f) W a := by
  refine le_trans (div_le_div_of_nonneg_right
    (I_rowLoss u t hd hDd hsize hw hb hinv a hf) (by positivity)) ?_
  have hn := I_nonneg u t (blockLoss_bdd a (pull_unit d hf).bdd hb)
    (blockLoss_nonneg a _ hw)
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hn)
      (by positivity)) ?_
  exact le_of_eq (by unfold err; push_cast; field_simp)

end Chowla.Ascent
