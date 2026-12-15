module

public import Chowla.Abelian.Parts
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Choosing a large residue sum

Reducing a weighted sum to one progression costs at most its period.
Keeping the initial point of the progression explicit lets the inverse
Weyl estimate control the leading coefficient without interpolation.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Abelian

def runs (N d a : ℕ) := if a < N then (N-1-a)/d + 1 else 0

variable {N d a j : ℕ} {B : ℝ} {ψ f : ℕ → ℂ}

lemma mem_runs (hd : 0 < d) :
    j < runs N d a ↔ a + d*j < N := by
  rw [runs]
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd,Nat.mul_comm j]
    omega
  · omega

lemma runs_le (hd : 0 < d) : runs N d a ≤ N := by
  by_contra! h
  have hm := (mem_runs hd).mp h
  have ht := Nat.le_mul_of_pos_left N hd
  omega

lemma class_eq (hd : 0 < d) (ha : a < d) (hp : Function.Periodic ψ d) (f : ℕ → ℂ) :
    (∑ n ∈ range N with n % d = a, ψ n * f n) =
      ψ a * ∑ j ∈ range (runs N d a), f (a+d*j) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a+d*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_runs hd).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have he : a + d*(n/d) = n := by rw [← h₂,Nat.mod_add_div]
    exact ⟨n/d,mem_range.mpr ((mem_runs hd).mpr (by rw [he];exact mem_range.mp h₁)),he⟩
  · intro j _
    have hp' : ψ (a+d*j) = ψ a := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm j] using hp.nsmul j a
    rw [hp']

theorem norm_unit_sum (hf : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by simp

theorem large_class (hd : 0 < d) (hdB : (d:ℝ) ≤ B)
    (hp : Function.Periodic ψ d) (hu : ∀ n, ‖ψ n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (N:ℝ) ≤ B * ‖∑ n ∈ range N, ψ n * f n‖) :
    ∃ a < d, ∃ L ≤ N, (N:ℝ) ≤ B^2 * L ∧
      (L:ℝ) ≤ B^2 * ‖∑ j ∈ range L, f (a+d*j)‖ := by
  have hb := (Nat.cast_nonneg d : (0:ℝ) ≤ d).trans hdB
  let G (a : ℕ) := ‖∑ j ∈ range (runs N d a), f (a+d*j)‖
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range d) G (nonempty_range_iff.mpr hd.ne')
  have hs' : (N:ℝ) ≤ B^2 * G a := by
    have he := sum_fiberwise_of_maps_to (s := range N) (t := range d)
      (g := fun n => n % d) (fun n _ => mem_range.mpr (Nat.mod_lt n hd))
      (fun n => ψ n * f n)
    refine hs.trans ?_
    rw [← he,sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∑ t ∈ range d, ‖∑ n ∈ range N with n % d = t, ψ n * f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ range d, G a := by
        refine sum_le_sum fun t ht => ?_
        rw [class_eq hd (mem_range.mp ht) hp,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hmax t ht)
      _ = (d:ℝ) * G a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdB (norm_nonneg _)
  exact ⟨a,mem_range.mp ha,_,runs_le hd,hs'.trans (mul_le_mul_of_nonneg_left
    (norm_unit_sum (fun n => hf (a+d*n)) _) (sq_nonneg B)),(Nat.cast_le.mpr
      (runs_le hd)).trans hs'⟩

end Chowla.Abelian

