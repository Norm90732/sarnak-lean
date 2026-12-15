module

public import Chowla.Rows.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Weighted block errors and dictionary changes of measure -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

abbrev Block (N : ℕ) := ℕ → ℕ → Fin N → ℝ

variable {N M H e m : ℕ} {u : Cut} {k : ℕ} {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {a b c : Block N}

def One (a : Block N) : Prop := ∀ X n i, |a X n i| ≤ 1

def distance (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, W (n+i.val) * (a i - b i)^2

def err (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) : ℝ :=
  I u k (fun X n => distance W n (a X n) (b X n))

def rowWeight (e : ℕ) (W : ℕ → ℝ) (n : ℕ) : ℝ := Erase.mark e n * W n

def tilt (e : ℕ) (W Z : ℕ → ℝ) (n : ℕ) : ℝ := rowWeight e W n * Z n

def view (N : ℕ) (Y : Obs) : Block N := fun X n i => Y X (n+i.val)

def select {ι : Type*} (A : ι → Fin N → ℝ) (a : ℕ → ℕ → ι) : Block N :=
  fun X n => A (a X n)

theorem one_view {Y : Obs} (h : UnitBound Y) (N : ℕ) : One (view N Y) :=
  fun _ _ _ => h _ _

theorem one_select {ι : Type*} {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a : ℕ → ℕ → ι) : One (select A a) := fun _ _ _ => h _ _

theorem One.bdd (ha : One a) (i : Fin N) : Bdd fun X n => a X n i :=
  ⟨1, fun X n => ha X n _⟩

theorem bdd_distance (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    Bdd fun X n => distance W n (a X n) (b X n) :=
  bdd_expect univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem err_expect (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k W a b =
      𝔼 i : Fin N, I u k (fun X n => W (n+i.val) * (a X n i - b X n i)^2) :=
  I_expect u k univ (fun i : Fin N => fun X n => W (n+i.val) * (a X n i - b X n i)^2)
    fun i _ => (hw.comp (· + i.val)).mul ((ha.bdd i).sub (hb.bdd i)).sq

theorem distance_nonneg (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b : Fin N → ℝ) :
    0 ≤ distance W n a b :=
  expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)

theorem distance_comm (W : ℕ → ℝ) (n : ℕ) (a b : Fin N → ℝ) :
    distance W n a b = distance W n b a :=
  expect_congr rfl fun _ _ => congrArg (_ * ·) (sub_sq_comm _ _)

theorem distance_triangle (hw : ∀ n, 0 ≤ W n) (n : ℕ) (a b c : Fin N → ℝ) :
    distance W n a b ≤ 2 * distance W n a c + 2 * distance W n c b := by
  unfold distance
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  have he : (a i-b i)^2 ≤ 2*(a i-c i)^2 + 2*(c i-b i)^2 := by
    nlinarith [sq_nonneg (a i+b i-2*c i)]
  linarith only [mul_le_mul_of_nonneg_left he (hw (n+i.val))]

theorem err_nonneg (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) : 0 ≤ err u k W a b :=
  I_nonneg u k (bdd_distance hw ha hb) fun _ _ => distance_nonneg h0 _ _ _

theorem err_comm (u : Cut) (k : ℕ) (W : ℕ → ℝ) (a b : Block N) :
    err u k W a b = err u k W b a :=
  I_congr u k fun _ _ _ _ => distance_comm _ _ _ _

theorem err_triangle (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (h0 : ∀ n, 0 ≤ W n) (ha : One a) (hb : One b) (hc : One c) :
    err u k W a b ≤ 2 * err u k W a c + 2 * err u k W c b := by
  have hx := (bdd_const 2).mul (bdd_distance hw ha hc)
  have hy := (bdd_const 2).mul (bdd_distance hw hc hb)
  refine (I_mono u k (bdd_distance hw ha hb) (hx.add hy)
    (fun _ _ => distance_triangle h0 _ _ _ _)).trans_eq ?_
  rw [I_add u k hx hy, I_const_mul u k _ (bdd_distance hw ha hc),
    I_const_mul u k _ (bdd_distance hw hc hb)]
  rfl

theorem err_add (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) :
    err u k (fun n => W n + Z n) a b = err u k W a b + err u k Z a b := by
  unfold err distance
  simp only [add_mul, expect_add_distrib]
  exact I_add u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)

theorem err_mono (u : Cut) (k : ℕ) (hw : Bdd fun _ n => W n)
    (hz : Bdd fun _ n => Z n) (ha : One a) (hb : One b) (hle : ∀ n, W n ≤ Z n) :
    err u k W a b ≤ err u k Z a b :=
  I_mono u k (bdd_distance hw ha hb) (bdd_distance hz ha hb)
    fun _ _ => expect_le_expect fun _ _ =>
      mul_le_mul_of_nonneg_right (hle _) (sq_nonneg _)

theorem sq_test {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |(x-y)^2| ≤ 4 := by
  rw [abs_pow]
  have he : |x-y| ≤ 2 := (abs_sub _ _).trans (by linarith)
  exact (pow_le_pow_left₀ (abs_nonneg _) he 2).trans (by norm_num : (2:ℝ)^2 ≤ 4)

variable [NeZero M]

theorem Geometry.mark_bdd (g : Geometry M N H e m W B) :
    Bdd fun _ n => rowWeight e W n := (g.marked.of_dvd g.period).bdd

theorem Geometry.mark_nonneg (g : Geometry M N H e m W B) (n) :
    0 ≤ rowWeight e W n := mul_nonneg (Erase.mark_nonneg _ _) (g.nonneg _)

theorem Geometry.tilt_bdd (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) :
    Bdd fun _ n => tilt e W Z n := g.mark_bdd.mul hz.depends.bdd

theorem Geometry.tilt_nonneg (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ) (n) :
    0 ≤ tilt e W Z n := mul_nonneg (g.mark_nonneg _) (hz.nonneg _)

theorem Geometry.change (u : Cut) (k : ℕ) (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (hc : log (Fintype.card (ι × ι)) + 18 ≤ t*H*δ)
    {A : ι → Fin N → ℝ} (h : ∀ a i, |A a i| ≤ 1)
    (a b : ℕ → ℕ → ι) :
    |err u k (tilt e W Z) (select A a) (select A b) -
      err u k (rowWeight e W) (select A a) (select A b)| ≤ k * (23*δ) := by
  let f (p : ι × ι) (i : Fin N) := (A p.1 i - A p.2 i)^2
  have hf (p i) : |f p i| ≤ 4 := sq_test (h _ _) (h _ _)
  have h1 := bdd_distance (g.tilt_bdd hz) (one_select h a) (one_select h b)
  have h0 := bdd_distance g.mark_bdd (one_select h a) (one_select h b)
  let D₁ (X n) := distance (tilt e W Z) n (select A a X n) (select A b X n)
  let D₀ (X n) := distance (rowWeight e W) n (select A a X n) (select A b X n)
  change |I u k D₁ - I u k D₀| ≤ _
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc f hf
    rw [← I_sub u k h1 h0]
    refine (I_mono u k (h1.sub h0) hG.bdd ?_).trans ?_
    · intro X n
      refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
      unfold distance rowSum
      rw [← expect_sub_distrib]
      exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
    rw [I_eq_mean u k M hG]
    exact mul_le_mul_of_nonneg_left hm (by positivity)
  obtain ⟨G, hG, hm, he⟩ := g.envelope hz hr hc (fun p i => -f p i)
    (fun p i => by rw [abs_neg]; exact hf p i)
  rw [← I_sub u k h0 h1]
  refine (I_mono u k (h0.sub h1) hG.bdd ?_).trans ?_
  · intro X n
    refine le_trans (le_of_eq ?_) (he (a X n,b X n) n)
    unfold distance rowSum
    rw [← expect_sub_distrib]
    exact expect_congr rfl fun i _ => by simp only [select, tilt, rowWeight, f]; ring
  rw [I_eq_mean u k M hG]
  exact mul_le_mul_of_nonneg_left hm (by positivity)

end Chowla.Rows
