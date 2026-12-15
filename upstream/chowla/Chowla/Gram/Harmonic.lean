module

public import Chowla.Gram.Pairing
public import Chowla.Levels.Cross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Four simultaneous removals on harmonic windows

Use one weight function dominated by the reciprocal masses for both
families. Uniform norm bounds on all finite windows avoid any assumptions
about summability outside the lower levels.
-/

@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate

namespace Chowla.Gram
open Levels Levels.Band Levels.Harmonic

variable {ι : Type*} {s : Finset ι} {w : ι → ℝ} {P Q : ι → Finset ℕ}
  {W : Waves} {f a b : Word} {X Y ε δ : ℝ} {h k : ℕ}

structure Bands (s : Finset ι) (P : ι → Finset ℕ) (w : ι → ℝ) : Prop where
  prime : ∀ i ∈ s, ∀ p ∈ P i, Nat.Prime p
  nonempty : ∀ i ∈ s, (P i).Nonempty
  small : ∀ i ∈ s, mass (P i) ≤ 1
  disjoint : Set.PairwiseDisjoint (↑s) P
  weight : ∀ i ∈ s, w i ≤ mass (P i)

/-- The real centered mark. -/
def gap (R : Finset ℕ) (n : ℕ) : ℝ := mark R n - 1

def timesGap (R : Finset ℕ) (a : Word) : Word := fun n => a n * gap R n

/-- Off-diagonal harmonic estimate for products of two tests. -/
def OffDiagonal (W : Waves) (X : ℝ) (h : ℕ) (R T : Finset ℕ) (δ : ℝ) : Prop :=
  ∀ a b : Word, InWindow X 4 a → InWindow X 4 b →
    W.Aligned h 1 a → W.Aligned h 1 b →
    ‖ip (fun n => ((gap R n * gap T n : ℝ) : ℂ))
      (fun n => b n * conj (a n))‖ ≤ δ

/-- A complete common window for all the tests. -/
def window (X : ℝ) : Finset ℕ :=
  (Iic ⌈X*16⌉₊).filter (fun n => X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16)

lemma mem_window {n : ℕ} : n ∈ window X ↔ X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
  rw [window, mem_filter]
  exact ⟨And.right, fun h => ⟨mem_Iic.mpr (by exact_mod_cast h.2.trans (Nat.le_ceil _)), h⟩⟩

lemma window_bound (hx : 0 < X) : Window (window X) 256 where
  positive := by
    intro n hn
    have hl := (mem_window.mp hn).1
    by_contra! h
    have : n = 0 := Nat.eq_zero_of_le_zero h
    simp [this] at hl
    exact hx.not_ge hl
  ratio := by
    intro n hn m hm
    have hr : (n:ℝ) ≤ 256*m := by linarith [(mem_window.mp hn).2,(mem_window.mp hm).1]
    exact_mod_cast hr

lemma on_window (ha : InWindow X 4 a) (n : ℕ) (hn : n ∉ window X) : a n = 0 := by
  by_contra h
  apply hn
  rw [mem_window]
  have hh := ha n h
  norm_num at hh
  exact hh

lemma mark_nonneg (R : Finset ℕ) (n : ℕ) : 0 ≤ mark R n := by
  have hm : 0 ≤ mass R := sum_nonneg fun p _ => by positivity
  exact mul_nonneg (inv_nonneg.mpr hm) (sum_nonneg fun p _ => by split <;> norm_num)

/-- The diagonal estimate costs at most three times the elementary
multiplicative diameter bound. -/
lemma gap_square {S R : Finset ℕ} (hS : Window S 256) (hp : ∀ p ∈ R, Nat.Prime p)
    (hr : R.Nonempty) (hb : mass R ≤ 1) :
    mass R * (∑ n ∈ S, gap R n ^ 2 / (n:ℝ)) ≤ 768 := by
  have hm := mass_pos hp hr
  have hu := hS.second_moment hp
  have hh := hS.harmonic
  norm_num at hu hh
  simp only [← one_div] at hh
  calc
    _ ≤ mass R * ∑ n ∈ S, (mark R n ^ 2 / (n:ℝ) + 1 / (n:ℝ)) := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => ?_) hm.le
      rw [← add_div]
      exact div_le_div_of_nonneg_right
        (by unfold gap; linarith only [mark_nonneg R n]) (Nat.cast_nonneg _)
    _ ≤ mass R * ((mass R)⁻¹ ^ 2 * (256 * mass R * mass R + 256 * mass R) + 256) := by
      rw [sum_add_distrib]
      rw [inv_pow]
      exact mul_le_mul_of_nonneg_left (add_le_add hu hh) hm.le
    _ = 512 * mass R + 256 := by field_simp; ring
    _ ≤ 768 := by linarith

def harmonicWeight (n : ℕ) : ℝ := (n:ℝ)⁻¹

lemma harmonic_nonneg (n : ℕ) : 0 ≤ harmonicWeight n := inv_nonneg.mpr (Nat.cast_nonneg _)

lemma pair_timesGap (R : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight f (timesGap R a) =
      ip (fun n => f n * ((mark R n:ℂ)-1)) a := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,gap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul,map_sub,map_one,Complex.conj_ofReal]
  ring

lemma pair_two_gaps (R T : Finset ℕ) (ha : InWindow X 4 a) :
    pair (window X) harmonicWeight (timesGap R a) (timesGap T b) =
      ip (fun n => ((gap R n * gap T n : ℝ) : ℂ)) (fun n => b n * conj (a n)) := by
  rw [ip, tsum_eq_sum (s := window X) (fun n hn => by simp [on_window ha n hn])]
  refine sum_congr rfl fun n _ => ?_
  simp only [timesGap,harmonicWeight,Complex.ofReal_inv,Complex.ofReal_natCast,
    Complex.ofReal_mul,map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
  ring

lemma diagonal {R : Finset ℕ} {v : ℝ} (hx : 0 < X) (hh : 0 < h)
    (hp : ∀ p ∈ R, Nat.Prime p) (hr : R.Nonempty) (hb : mass R ≤ 1)
    (hv : v ≤ mass R) (ha : W.Aligned h 1 a) :
    v * ‖pair (window X) harmonicWeight (timesGap R a) (timesGap R a)‖ ≤ 768 := by
  apply le_trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _))
  rw [norm_pair_self (fun n _ => harmonic_nonneg n)]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (mass_pos hp hr).le)
    (gap_square (window_bound hx) hp hr hb)
  intro n _
  rw [harmonicWeight, ← div_eq_inv_mul, timesGap, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (ha.bound hh n)))
    (Nat.cast_nonneg _)

def Valid (W : Waves) (R : Finset ℕ) (X : ℝ) (h : ℕ) (v : Word) : Prop :=
  ∃ a, InWindow X 4 a ∧ W.Aligned h 1 a ∧ v = timesGap R a

lemma witness (W : Waves) (R : Finset ℕ) (X ε : ℝ) (h : ℕ) (f : Word) :
    ∃ v, Valid W R X h v ∧
      (¬Removes W f R X h ε → ε ≤ ‖pair (window X) harmonicWeight f v‖) := by
  by_cases hr : Removes W f R X h ε
  · exact ⟨timesGap R 0, ⟨0, fun n hn => (hn rfl).elim,
      (Waves.Aligned.zero W h).mono zero_le_one,rfl⟩, fun h => (h hr).elim⟩
  · unfold Removes at hr
    push Not at hr
    obtain ⟨a,k,hk,hw,ha,hfail⟩ := hr
    have hk' : 0 < k := zero_lt_one.trans_le hk
    have hs := ha.scale (inv_nonneg.mpr hk'.le)
    rw [inv_mul_cancel₀ hk'.ne'] at hs
    refine ⟨timesGap R (k⁻¹ • a), ⟨_,hw.scale _,hs,rfl⟩, fun _ => ?_⟩
    rw [pair_timesGap R (hw.scale _), ip_real_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hk'.le), le_inv_mul_iff₀ hk']
    exact hfail.le

/-- Control the exceptional bands for one level and one family. -/
theorem harmonic_control (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (hx : 0 < X) (hh : 0 < h)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ) :
    Control s w ε (100 * (768 + δ * ∑ i ∈ s, w i)) (fun i => Removes W f (P i) X h ε) := by
  refine control_of_pair (Valid := fun i => Valid W (P i) X h)
    (f := f) (S := window X) hw hδ (by norm_num) (by norm_num)
    (fun n _ => harmonic_nonneg n) ?_ ?_ ?_ (fun i _ => witness W (P i) X ε h f)
  · simpa only [harmonicWeight, ← div_eq_inv_mul] using hf _ (window_bound hx)
  · rintro i hi _ ⟨a,_,ha,rfl⟩
    exact diagonal hx hh (hp.prime i hi) (hp.nonempty i hi) (hp.small i hi) (hp.weight i hi) ha
  · rintro i hi j hj hne _ _ ⟨a,wa,ha,rfl⟩ ⟨b,wb,hb,rfl⟩
    rw [pair_two_gaps _ _ wa]
    exact ho i hi j hj hne a b wa wb ha hb

/-- Four estimates with a single index. No comparison factor between
the two masses is needed after taking a common lower weight. -/
theorem four_of_offdiag (hw : ∀ i ∈ s, 0 ≤ w i) (hδ : 0 ≤ δ) (he : 0 ≤ ε)
    (hx : 0 < X) (hh : 0 < h) (hy : 0 < Y) (hk : 0 < k)
    (hf : ∀ S, Window S 256 → ∑ n ∈ S, ‖f n‖^2/(n:ℝ) ≤ 100)
    (hp : Bands s P w) (hq : Bands s Q w)
    (opx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (P i) (P j) δ)
    (oqx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W X h (Q i) (Q j) δ)
    (opy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (P i) (P j) δ)
    (oqy : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → OffDiagonal W Y k (Q i) (Q j) δ)
    (hb : 4 * (100 * (768 + δ * ∑ i ∈ s, w i)) < (∑ i ∈ s, w i) * ε^2) :
    ∃ i ∈ s, Removes W f (P i) X h ε ∧ Removes W f (Q i) X h ε ∧
      Removes W f (P i) Y k ε ∧ Removes W f (Q i) Y k ε :=
  select_four hw he (harmonic_control hw hδ hx hh hf hp opx)
    (harmonic_control hw hδ hx hh hf hq oqx)
    (harmonic_control hw hδ hy hk hf hp opy) (harmonic_control hw hδ hy hk hf hq oqy) hb

end Chowla.Gram
