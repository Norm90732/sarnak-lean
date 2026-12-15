module

public import Chowla.Law.Swap
public import Chowla.Erase.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # The first multiple and the positions along a divisor row

On the positive integers the first multiple at or after n has quotient
one plus the integer quotient of n−1. Under an ordinary cutoff each
lower sample is therefore repeated d times exactly.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Erase
namespace Chowla.Ascent

/-- Quotient at the first multiple in the upper block. -/
def base (d n : ℕ) := (n-1)/d + 1

variable {d n v H N : ℕ}

theorem hit_position (hd : 0 < d) (hn : 0 < n) (hh : d ∣ n+v) :
    n+v = d * (base d n + v/d) := by
  let r := (n-1)%d + 1 + v%d
  have hr : n+v = r + d*((n-1)/d + v/d) := by
    rw [mul_add]
    unfold r
    have h₁ := Nat.mod_add_div (n-1) d
    have h₂ := Nat.mod_add_div v d
    omega
  have hrd : d ∣ r := (Nat.dvd_add_left (dvd_mul_right d _)).mp (hr ▸ hh)
  have hrlo : d ≤ r := Nat.le_of_dvd (by unfold r; omega) hrd
  have hrhi : r < d+d := by
    unfold r
    have := Nat.mod_lt (n-1) hd
    have := Nat.mod_lt v hd
    omega
  have hr' : r = d := by
    by_contra h
    have hx := Nat.le_of_dvd (show 0 < r-d by omega) (Nat.dvd_sub hrd (dvd_refl _))
    omega
  rw [hr, hr', base]
  ring

/-- Position in the preceding word read at a hit. -/
def index (hd : 0 < d) (hsize : N ≤ d*H) (v : Fin N) : Fin H :=
  ⟨v.val / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.mul_comm]
    exact v.isLt.trans_le hsize)⟩

theorem sum_hits_le (hd : 0 < d) (hn : 0 < n) (hsize : N ≤ d*H)
    (w : Fin N → ℝ) (g : Fin H → ℝ)
    (hmiss : ∀ v : Fin N, ¬ d ∣ n + v.val → w v = 0)
    (hhit : ∀ v : Fin N, d ∣ n + v.val → w v = g (index hd hsize v))
    (hg : ∀ i, 0 ≤ g i) :
    ∑ v, w v ≤ ∑ i, g i := by
  let S := univ.filter fun v : Fin N => d ∣ n + v.val
  have hinj : Set.InjOn (index hd hsize) S := by
    intro v hv u hu he
    have h₁ := hit_position hd hn (mem_filter.mp hv).2
    have h₂ := hit_position hd hn (mem_filter.mp hu).2
    have he' : v.val / d = u.val / d := congrArg Fin.val he
    rw [he'] at h₁
    exact Fin.ext (Nat.add_left_cancel (h₁.trans h₂.symm))
  rw [← sum_subset (subset_univ S) (fun v hv h => hmiss v
    (fun hd' => h (mem_filter.mpr ⟨hv,hd'⟩)))]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (S.image (index hd hsize))) (fun i _ _ => hg i))
  rw [sum_image hinj]
  exact le_of_eq (sum_congr rfl fun v hv => hhit v (mem_filter.mp hv).2)

theorem sum_base (hd : 0 < d) (g : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ range (d*N), g (base d (i+1))) = d * ∑ j ∈ range N, g (j+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, mul_add]
    congr 1
    have he (i : ℕ) (hi : i ∈ range d) : g (base d (d*N+i+1)) = g (N+1) := by
      simp only [base, Nat.add_sub_cancel, Nat.mul_add_div hd,
        Nat.div_eq_of_lt (mem_range.mp hi), add_zero]
    rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]

theorem I_base (u : Cut) (t : ℕ) (hd : 0 < d) {g : Obs} (hg : Bdd g) :
    I u (d*t) (fun X n => g X (base d n)) = d * I u t g := by
  rw [← I_const_mul u t _ hg]
  have he : raw (d*t) (fun X n => g X (base d n)) =
      raw t (fun X n => (d : ℝ) * g X n) := by
    funext X
    rw [raw, raw, Nat.mul_assoc, sum_base hd (g X), ← mul_sum]
  unfold I
  rw [he]

end Chowla.Ascent
