module

public import Chowla.Rows.Quotient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pullback of the true dictionary word and covariance loss -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l M m F : ℕ} {u : Cut} {B C τ : ℝ} {W Z : ℕ → ℝ}
variable {Y : Obs} {a : Block H}

theorem pull_coord (he : 0 < e) (hn : N ≤ e*H) (hi : ∀ n, Z (e*n) = Z n)
    (a : Block H) (Y : Obs) (X n : ℕ) (v : Fin N) :
    rowWeight e Z (n+v.val) * (pull he hn a X n v - view N Y X n v)^2 =
      Erase.mark e (n+v.val) *
        (Z (origin e n + (index he hn v).val) *
          (a X (origin e n) (index he hn v) -
            divided H e Y X (origin e n) (index he hn v))^2) := by
  by_cases hh : e ∣ n+v.val
  · unfold rowWeight pull view divided
    simp only [index]
    have hs (x y : ℝ) : (L e*x-y)^2 = (x-L e*y)^2 := by
      have h : x-L e*y = L e*(L e*x-y) := by
        rw [mul_sub, ← mul_assoc, ← sq, L_sq he, one_mul]
      rw [h, mul_pow, L_sq he, one_mul]
    rw [hit_identity he hh, hi, hs, mul_assoc]
  simp [rowWeight, Erase.mark, hh]

theorem pull_err (u : Cut) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hl : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (ha : One a) (hy : UnitBound Y) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      (e:ℝ) * (3 * err u l Z a (divided H e Y)) := by
  have hd := one_divided H he hy
  have hm : Bdd fun _ n => Erase.mark e n := by simpa using bdd_mark e 0
  let D (i : Fin H) : Obs := fun X n => Z (n+i.val)*(a X n i - divided H e Y X n i)^2
  have hd' (i) : Bdd (D i) :=
    (hz.comp (· + i.val)).mul ((ha.bdd i).sub (hd.bdd i)).sq
  have hp (i X n) : 0 ≤ D i X n := mul_nonneg (hz0 _) (sq_nonneg _)
  rw [err_expect u k (show Bdd fun _ n => rowWeight e Z n from hm.mul hz)
      (one_pull he hn ha) (one_view hy N),
    err_expect u l hz ha hd]
  have hc := expect_quotient he hn hN hH hl (fun i => I u l (D i))
    (fun i => I_nonneg u l (hd' i) (hp i))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg e : (0:ℝ) ≤ e))
  rw [mul_expect]
  refine expect_le_expect fun v _ => ?_
  refine le_trans (le_of_eq ?_) (slice_bound u he hkl v.val
    (hd' (index he hn v)) (hp (index he hn v)))
  exact I_congr u k fun X n _ _ => pull_coord he hn hi a Y X n v

theorem divided_err (hy : Fit u F Y τ) (he : 0 < e) (hH : 0 < H) (hl : e*l ≤ F)
    (hz : Bdd fun _ n => Z n) (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) :
    err u l Z (view H Y) (divided H e Y) ≤ C * (4*τ) := by
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  let G : Obs := fun X n => (Y X (e*n) - L e*Y X n)^2
  have hg : Bdd G := ((hy.bound.bdd.comp (e * ·)).sub
    ((bdd_const (L e)).mul hy.bound.bdd)).sq
  have hs (X n i) : (view H Y X n i - divided H e Y X n i)^2 = G X (n+i.val) := by
    have heq : view H Y X n i - divided H e Y X n i =
        -L e * (Y X (e*(n+i.val)) - L e*Y X (n+i.val)) := by
      rw [neg_mul, mul_sub, ← mul_assoc (L e) (L e), ← sq, L_sq he, one_mul, neg_sub]
      rfl
    rw [heq, mul_pow, neg_sq, L_sq he, one_mul]
  rw [err_expect u l hz (one_view hy.bound H) (one_divided H he hy.bound)]
  simp_rw [hs]
  refine le_trans (expect_le_expect (g := fun _ => C*(4*τ)) ?_) (Fintype.expect_const _).le
  intro i _
  have hi := hg.comp (· + i.val)
  refine le_trans (I_mono u l ((hz.comp (· + i.val)).mul hi) ((bdd_const C).mul hi)
    (fun _ _ => mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _))) ?_
  rw [I_const_mul _ _ _ hi, I_shift u l hg]
  exact mul_le_mul_of_nonneg_left (hy.covariance he hl) hc

theorem true_err (hy : Fit u F Y τ) (he : 0 < e) (hn : N ≤ e*H)
    (hN : 0 < N) (hH : 0 < H) (hs : e*H ≤ 3*N)
    (hkl : k ≤ e*l) (hl : e*l ≤ F) (hz : Bdd fun _ n => Z n)
    (hz0 : ∀ n, 0 ≤ Z n) (hi : ∀ n, Z (e*n) = Z n)
    (hc : 0 ≤ C) (hb : ∀ n, Z n ≤ C) (ha : One a) :
    err u k (rowWeight e Z) (pull he hn a) (view N Y) ≤
      6*(e:ℝ) * (err u l Z a (view H Y) + C*(4*τ)) := by
  apply (pull_err u he hn hN hH hs hkl hz hz0 hi ha hy.bound).trans
  have htri := err_triangle u l hz hz0 ha (one_divided H he hy.bound) (one_view hy.bound H)
  have hdiv := divided_err hy he hH hl hz hc hb
  have hp : 0 ≤ (e:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left htri hp, mul_le_mul_of_nonneg_left hdiv hp]

end Chowla.Rows
