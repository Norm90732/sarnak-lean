module

public import Chowla.Freeze.Progression
public import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Freezing a slowly varying approximation on one residue class -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Freeze
variable {N m a n : ℕ} {H R V : ℝ} {f g : ℕ → ℂ}

structure Cell (N m : ℕ) (H R V : ℝ) (f : ℕ → ℂ) (a n : ℕ) : Prop where
  pos : 0 < n
  long : H / V ≤ n
  last : a + m*(n-1) < N
  width : ∀ j < n, (m:ℝ)*j ≤ N * (1/(2*R^2))
  signal : R⁻¹ ≤ ‖𝔼 j ∈ range n, f (a + m*j)‖

lemma Cell.lt (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    a + m*j < N :=
  (Nat.add_le_add_left (Nat.mul_le_mul_left m (show j ≤ n-1 by omega)) a).trans_lt h.last

lemma Cell.start (h : Cell N m H R V f a n) : a < N :=
  (Nat.le_add_right _ _).trans_lt h.last

lemma Cell.distance (h : Cell N m H R V f a n) {j : ℕ} (hj : j < n) :
    |((a+m*j:ℕ):ℝ)-a| ≤ N * (1/(2*R^2)) := by
  rw [Nat.cast_add, Nat.cast_mul, add_sub_cancel_left, abs_of_nonneg (by positivity)]
  exact h.width j hj

lemma Cell.retain (h : Cell N m H R V f a n) (hR : 1 ≤ R) (hV : 2*R ≤ V)
    (hfg : ∀ j < n, ‖f (a + m*j) - g j‖ ≤ R * (1/(2*R^2))) :
    V⁻¹ ≤ ‖𝔼 j ∈ range n, g j‖ := by
  have hr := zero_lt_one.trans_le hR
  refine le_trans ?_ (Freeze.retain h.pos h.signal hfg)
  rw [← one_div V]
  refine (one_div_le_one_div_of_le (by positivity) hV).trans_eq ?_
  field_simp
  ring

lemma big (hR : 1 ≤ R) (hV : 8*R^4 ≤ V) : 2*R ≤ V := by
  have hr : R ≤ R^4 := le_self_pow₀ hR (by decide)
  linarith

theorem exists_cell (hm : 0 < m) (hmb : (m:ℝ) ≤ R) (hR : 1 ≤ R)
    (hV : 8*R^4 ≤ V) (hH : V ≤ H) (hN : H ≤ N*R)
    (hf : R⁻¹ ≤ ‖𝔼 j ∈ range N, f j‖) :
    ∃ a n : ℕ, Cell N m H R V f a n := by
  have hr := zero_lt_one.trans_le hR
  have hv := lt_of_lt_of_le (by positivity : 0 < 8*R^4) hV
  have hh := hv.trans_le hH
  let L := ⌈H / V⌉₊
  have hL : 0 < L := Nat.ceil_pos.mpr (by positivity)
  have hL' : (L:ℝ) ≤ 2*(H / V) := by
    have h1 := (one_le_div hv).mpr hH
    have h2 : (L:ℝ) < H / V + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [h1,h2]
  have hw : (m:ℝ) * (2*L) ≤ N * (1/(2*R^2)) := by
    calc
      _ ≤ R * (2*(2*(H/V))) :=
        mul_le_mul hmb (mul_le_mul_of_nonneg_left hL' (by norm_num)) (by positivity) hr.le
      _ ≤ R * (2*(2*((N*R)/(8*R^4)))) := by
        gcongr
      _ = _ := by field_simp; ring
  have hfit : m*L ≤ N := by
    have h1 : 1/(2*R^2) ≤ 1 := (div_le_one (by positivity)).mpr
      (by nlinarith [one_le_pow₀ hR (n := 2)])
    have h2 := hw.trans (mul_le_of_le_one_right (Nat.cast_nonneg N) h1)
    exact_mod_cast (show (m:ℝ)*L ≤ N from (mul_le_mul_of_nonneg_left
      (show (L:ℝ) ≤ 2*L by linarith [Nat.cast_nonneg (α := ℝ) L]) (by positivity)).trans h2)
  obtain ⟨a,n,hn,hn',hl,hs⟩ := progression hm hL hfit hf
  refine ⟨a,n,hL.trans_le hn,(Nat.le_ceil _).trans (Nat.cast_le.mpr hn),hl,?_,hs⟩
  intro j hj
  exact (mul_le_mul_of_nonneg_left (show (j:ℝ) ≤ 2*L by exact_mod_cast (hj.trans hn').le)
    (Nat.cast_nonneg m)).trans hw

end Chowla.Freeze
