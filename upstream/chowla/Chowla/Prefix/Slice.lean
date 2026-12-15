module

public import Chowla.Prefix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pulling back one prefix divisor

The marked cost on a prefix of length `16 * T` dominates the cost on the
multiples of `d` through `2 * d`. After division the extra weight is unchanged.
Covariance of a finite-accuracy fit accounts for the remaining sign.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {u : Cut} {F : ℕ} {t c : ℝ} {f : Obs} {C : B → Obs}

/-- Error under a single upper prediction, before introducing the prefix divisor. -/
def rowError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) : Obs :=
  fun X n => |f X n - C b X (p*n)|

/-- Error after pulling back by one prefix divisor and correcting the sign. -/
def localError (f : Obs) (C : B → Obs) (p : ℕ) (b : B) (i : ι b) : Obs := fun X n =>
  A.U b i n * |f X n - L (A.d b i) * C b X (A.d b i * (p*n))|

omit [Fintype B] in
theorem rowError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) :
    Bdd (rowError f C p b) :=
  (hf.bdd.sub ((hC b).bdd.comp (p * ·))).abs

theorem localError_bdd (hf : UnitBound f) (hC : ∀ b, UnitBound (C b)) (p : ℕ)
    (b : B) (i : ι b) : Bdd (A.localError f C p b i) :=
  (A.U_bdd b i).mul
    (hf.bdd.sub ((bdd_const _).mul ((hC b).bdd.comp (fun n => A.d b i * (p*n))))).abs

private theorem cov_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F) (b : B) (i : ι b) :
    I u 2 (fun X n => A.U b i n * |f X (A.d b i * n) - L (A.d b i) * f X n|) ≤
      c * (3*t) := by
  have hcov := hf.covariance (b := 2) (A.d_pos b i) (by
    have := A.d_hi b i
    have := hF b
    omega)
  have h₁ := hf.bound.bdd.comp (A.d b i * ·)
  have h₂ := (bdd_const (L (A.d b i))).mul hf.bound.bdd
  have hd := (h₁.sub h₂).abs
  refine (I_mono u 2 ((A.U_bdd b i).mul hd) ((bdd_const c).mul hd)
    (fun X n => mul_le_mul_of_nonneg_right (hcap b i n) (abs_nonneg _))).trans ?_
  rw [I_const_mul u 2 _ hd]
  apply mul_le_mul_of_nonneg_left _ hc
  have hs := I_dist_sq_le u 2 h₁ h₂
  rw [Nat.cast_ofNat] at hs
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [hs, hcov, sq_nonneg t]

/-- Mark restriction and dilation, with the precise normalization cost. -/
theorem slice (u : Cut) (b : B) (i : ι b) {e : Obs} (he : Bdd e)
    (he₀ : ∀ X n, 0 ≤ e X n) :
    I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) ≤
      I u (16*A.T b) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) /
        (A.T b : ℝ) := by
  have hd := A.d_pos b i
  have hT : (0:ℝ) < A.T b := Nat.cast_pos.mpr (A.T_pos b)
  have h := I_prefix u (show A.d b i * 2 ≤ 16*A.T b from by have := A.d_hi b i; omega)
    (((bdd_mark (A.d b i) 0).mul (A.U_bdd b i)).mul he)
    (fun X n => mul_nonneg (mul_nonneg (Erase.mark_nonneg _ _) (A.U_nonneg b i n)) (he₀ X n))
  simp only [Nat.add_zero] at h
  have eq :
      I u (A.d b i * 2) (fun X n => (Erase.mark (A.d b i) n * A.U b i n) * e X n) =
        (A.d b i : ℝ) * I u 2 (fun X n => A.U b i n * e X (A.d b i * n)) := by
    simp only [Erase.mark, ite_mul, zero_mul, mul_assoc]
    rw [I_dilate u 2 (fun X n => (A.d b i : ℝ) * (A.U b i n * e X n)) hd]
    simp only [A.U_d]
    exact I_const_mul _ _ _ ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
  rw [le_div_iff₀ hT, mul_comm]
  refine le_trans ?_ h
  rw [eq]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (A.d_lo b i))
    (I_nonneg u 2 ((A.U_bdd b i).mul (he.comp (A.d b i * ·)))
      (fun _ n => mul_nonneg (A.U_nonneg b i n) (he₀ _ _)))

private theorem sign_change {d : ℕ} (hd : 0 < d) (x y : ℝ) :
    |x - L d * y| = |L d * x - y| := by
  calc
    _ = |L d * (x - L d * y)| := by rw [abs_mul, abs_L_eq hd, one_mul]
    _ = _ := by rw [mul_sub, ← mul_assoc, ← sq, L_sq hd, one_mul]

/-- The cost for one hidden label is paid by the corresponding marked
upper error and by a single covariance term. -/
theorem local_bound (hf : Fit u F f (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hcap : ∀ b i n, A.U b i n ≤ c) (hF : ∀ b, 6*A.T b ≤ F)
    (hC : ∀ b, UnitBound (C b)) (p : ℕ) (b : B) (i : ι b) :
    I u 2 (A.localError f C p b i) ≤ c * (3*t) +
      I u (16*A.T b) (fun X n =>
        (Erase.mark (A.d b i) n * A.U b i n) * rowError f C p b X n) / (A.T b : ℝ) := by
  have he := rowError_bdd hf.bound hC p b
  have h₁ := (A.U_bdd b i).mul ((hf.bound.bdd.comp (A.d b i * ·)).sub
    ((bdd_const (L (A.d b i))).mul hf.bound.bdd)).abs
  have h₂ := (A.U_bdd b i).mul (he.comp (A.d b i * ·))
  refine le_trans ?_ (add_le_add (A.cov_bound hf ht hc hcap hF b i)
    (A.slice u b i he (fun _ _ => abs_nonneg _)))
  rw [← I_add u 2 h₁ h₂]
  apply I_mono u 2 (A.localError_bdd hf.bound hC p b i) (h₁.add h₂)
  intro X n
  rw [localError, rowError, ← mul_add, sign_change (A.d_pos b i),
    abs_sub_comm (f X (A.d b i * n)), mul_left_comm p (A.d b i)]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (A.U_nonneg b i n)

end Family

end Chowla.Prefix
