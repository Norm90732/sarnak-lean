module

public import Chowla.MarkedArithmetic.SceneBounds
public import Chowla.MarkedArithmetic.Powers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {i j n : ℕ}

lemma SceneBounds.ranges (h : SceneBounds D j) (hi : i ≤ j+1)
    (hn : exp (exp (7*log (R D.x))) ≤ n)
    {N : ℝ} (hn₀ : 1 ≤ N) (hn₁ : N ≤ 2*D.Q) :
    Range i n D.P 2 ((R D.x)^5) N (log D.h) (log (R D.x)) := by
  have hr : 0 < R D.x := zero_lt_one.trans_le h.rad
  have hp : 1 ≤ (D.P:ℝ) := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  have hh : 1 ≤ (D.h:ℝ) := hp.trans (hpq.trans (Nat.cast_le.mpr h.width))
  have hi' : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hi
  refine ⟨h.large,?_,hp,?_,by norm_num,le_rfl,h.inner.hpos,?_,hn₀,hn₁.trans h.capQ,
    log_nonneg hh,?_,hn⟩
  · linarith only [hi',h.slots,h.large]
  · exact (show (D.P:ℝ) ≤ 2*D.Q by linarith only [hp,hpq]).trans h.capQ
  · have he : (R D.x)^5 = exp (5*log (R D.x)) := by
      rw [show (5:ℝ)=↑(5:ℕ) by norm_num,exp_nat_mul,exp_log hr]
    rw [he]
    exact exp_le_exp.mpr (by linarith only [h.large])
  · exact (log_le_iff_le_exp (zero_lt_one.trans_le hh)).mpr h.capH

lemma SceneBounds.cofactor (h : SceneBounds D j) :
    Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  have hp := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  apply h.ranges (by omega) _ (by linarith only [hp]) (by linarith only [hpq])
  have hq : 0 < (D.Q:ℝ) := by linarith only [hp,hpq]
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hq]
  exact h.volume.trans (by linarith only [Nat.cast_nonneg D.X (α:=ℝ)])

lemma SceneBounds.joint (h : SceneBounds D j) :
    Range (j+1) D.X D.P 2 ((R D.x)^5) (2*D.Q) (log D.h) (log (R D.x)) := by
  have hq := h.inner.ppos.trans (Nat.cast_le.mpr h.order)
  apply h.ranges le_rfl _ (by linarith only [hq]) le_rfl
  exact (le_mul_of_one_le_right (exp_pos _).le hq).trans h.volume

theorem scene_nu (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, BandBounds D.S D.P D.P ((R D.x)^5) ∧
      exp (exp (log (R D.x))/log (R D.x)) ≤ D.P ∧
      Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  filter_upwards [scene_bounds ha hb hB hC j] with D h
  exact ⟨h.inner,h.psave,h.cofactor⟩

end Chowla.MarkedArithmetic
