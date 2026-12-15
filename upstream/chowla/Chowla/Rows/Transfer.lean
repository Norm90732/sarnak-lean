module

public import Chowla.Rows.Training
public import Chowla.Rows.Pullback
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing the fitted row from one auxiliary weight to another -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N M H e m : ℕ} [NeZero M] {W Z S : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def full (W Z S : ℕ → ℝ) (n : ℕ) := W n * (1 + Z n + S n)

def out (e : ℕ) (W S : ℕ → ℝ) (n : ℕ) := rowWeight e W n * (1 + S n)

theorem Geometry.w_bdd (g : Geometry M N H e m W B) : Bdd fun _ n => W n :=
  (g.depends.of_dvd g.base).bdd

theorem Geometry.full_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) : Bdd fun _ n => full W Z S n :=
  g.w_bdd.mul (((bdd_const 1).add hz.depends.bdd).add hs.depends.bdd)

theorem Geometry.full_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (n) : 0 ≤ full W Z S n :=
  mul_nonneg (g.nonneg _) (add_nonneg (add_nonneg zero_le_one (hz.nonneg _)) (hs.nonneg _))

theorem Geometry.out_bdd (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ) :
    Bdd fun _ n => out e W S n := g.mark_bdd.mul ((bdd_const 1).add hs.depends.bdd)

theorem Geometry.out_nonneg (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (n) : 0 ≤ out e W S n :=
  mul_nonneg (g.mark_nonneg _) (add_nonneg zero_le_one (hs.nonneg _))

theorem Geometry.err_out (g : Geometry M N H e m W B) (hs : Auxiliary M H e m S R δ)
    (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (out e W S) a b =
      err u k (rowWeight e W) a b + err u k (tilt e W S) a b := by
  rw [← err_add u k g.mark_bdd (g.tilt_bdd hs) ha hb]
  congr 1
  funext n
  simp [out, tilt, mul_add]

theorem Geometry.err_full (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hs : Auxiliary M H e m S R δ) (u : Cut) (k : ℕ) {a b : Block N} (ha : One a) (hb : One b) :
    err u k (rowWeight e (full W Z S)) a b =
      err u k (tilt e W Z) a b + err u k (out e W S) a b := by
  rw [← err_add u k (g.tilt_bdd hz) (g.out_bdd hs) ha hb]
  congr 1
  funext n
  unfold full out tilt rowWeight
  ring

/-- Both fitting operations use the same inequality. The first has a single
reference word. The second has a separate reference word at each composite
divisor. -/
theorem Geometry.transfer (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {Y : Block N} (hy : One Y) {E : ℝ}
    (htrain : err u k (tilt e W Z) (select A a) (select A b) ≤
      8 * err u k (tilt e W Z) (select A b) Y + 8 * E) :
    err u k (out e W S) (select A a) Y ≤
      32 * (err u k (rowWeight e (full W Z S)) (select A b) Y + E) + 138 * k * δ := by
  have ha := one_select h a
  have hb := one_select h b
  have hz' := (abs_le.mp (g.change u k hz hr hc h a b)).1
  have hs' := (abs_le.mp (g.change u k hs hr hc h a b)).2
  have ht := err_triangle u k (g.out_bdd hs) (g.out_nonneg hs) ha hy hb
  have hp := err_nonneg u k (g.out_bdd hs) (g.out_nonneg hs) hb hy
  rw [g.err_out hs u k ha hb] at ht
  rw [g.err_full hz hs u k hb hy]
  linarith only [htrain, hz', hs', ht, hp]

/-- Lift all entries of the finite lower dictionary to the coordinates of
a divisibility row. Only the locations at hits matter. -/
def liftWords (he : 0 < e) (hn : N ≤ e*H) (A : ι → Fin H → ℝ) (a : ι) (v : Fin N) :=
  L e * A a (index he hn v)

omit [Fintype ι] [Nonempty ι] in
theorem lift_one {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (he : 0 < e) (hn : N ≤ e*H) (a : ι) (v : Fin N) :
    |liftWords he hn A a v| ≤ 1 := by
  rw [liftWords, abs_mul, abs_L_eq he, one_mul]
  exact h _ _

theorem Geometry.fit (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hs : Auxiliary M H e m S R δ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin H → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) {u : Cut} {k l F : ℕ} {Y : Obs} {τ C : ℝ} (hy : Fit u F Y τ)
    (hkl : k ≤ e*l) (hl : e*l ≤ F)
    (hi : ∀ n, full W Z S (e*n) = full W Z S n)
    (hC : 0 ≤ C) (hbound : ∀ n, full W Z S n ≤ C)
    {E : ℝ} (htrain : err u k (tilt e W Z) (select (liftWords g.divisor g.short A) a)
      (pull g.divisor g.short (select A b)) ≤
        8 * err u k (tilt e W Z) (pull g.divisor g.short (select A b)) (view N Y) + 8 * E) :
    err u k (out e W S) (select (liftWords g.divisor g.short A) a) (view N Y) ≤
      32 * (6 * (e:ℝ) * (err u l (full W Z S) (select A b) (view H Y) + C*(4*τ)) + E) +
        138 * k * δ := by
  have h₁ := g.transfer u k hz hs hr hc (lift_one h g.divisor g.short)
    a (fun X n => b X (origin e n)) (one_view hy.bound N) htrain
  have h₂ := true_err hy g.divisor g.short g.positive g.length g.long hkl hl
    (g.full_bdd hz hs) (g.full_nonneg hz hs) hi hC hbound (one_select h b)
  exact h₁.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl)
    (by norm_num)) le_rfl)

end Chowla.Rows
