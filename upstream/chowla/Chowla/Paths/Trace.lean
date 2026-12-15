module

public import Chowla.Paths.Comparison

/-! # Spectral truncation of the edge kernel

The proof of the diagonal estimate pairs the row inequality directly with
the diagonal itself. This gives the stronger absorption condition using r⁴.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε r : ℝ} {T : α → α → ℝ}

theorem row_sq (h : Bounds w T) (f : α → ℝ) (x : α) :
    step w T f x ^ 2 ≤ step w T (fun y => f y ^ 2) x := by
  have hn (y : α) : 0 ≤ T x y * f y ^ 2 := mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc : step w T f x ^ 2 ≤ deg w T x univ * step w T (fun y => f y ^ 2) x :=
    avg_cauchy (fun _ _ => h.nonneg _ _) (fun _ _ => hn _) fun _ _ => by ring_nf; exact le_rfl
  exact hc.trans (mul_le_of_le_one_left (avg_nonneg h.hw fun _ _ => hn _) (h.row x))

namespace Frame
variable [DecidableEq α] (F : Frame w T)

/-- Spectral weights after retaining both signs of the large spectrum. -/
def keep (r : ℝ) (i : α) : ℝ := if r ≤ |F.val i| then F.val i else 0

def energy (r : ℝ) : ℝ := ∑ i, F.keep r i ^ 2

def g (r : ℝ) := diagonalMass F.e (F.keep r)

theorem g_nn (r : ℝ) (x : α) : 0 ≤ F.g r x := diagonalMass_nonneg _ _ _

theorem energy_nn (r : ℝ) : 0 ≤ F.energy r := sum_nonneg fun _ _ => sq_nonneg _

theorem g_mean (r : ℝ) : avg w univ (F.g r) = ∑ i, |F.keep r i| := by
  unfold g diagonalMass
  simp only [avg_sum, mul_avg]
  apply sum_congr rfl
  intro i _
  have he := F.unit i
  rw [dot_sq] at he
  rw [he, mul_one]

theorem g_mean_le (r : ℝ) : r * avg w univ (F.g r) ≤ F.energy r := by
  rw [g_mean, mul_sum]
  apply sum_le_sum
  intro i _
  unfold keep
  split
  · rename_i hi
    have he := mul_le_mul_of_nonneg_right hi (abs_nonneg (F.val i))
    simpa only [← sq, sq_abs] using he
  · simp

theorem g_lower (h : Bounds w T) (hr : 0 ≤ r) (x : α) :
    r ^ 2 * F.g r x ≤ step w T (F.g r) x := by
  unfold g diagonalMass step
  simp only [mul_sum, avg_sum]
  apply sum_le_sum
  intro i _
  have h1 := row_sq h (F.e i) x
  rw [F.eigen, mul_pow] at h1
  unfold step at h1
  unfold keep
  split
  · rename_i hi
    have h2 : r ^ 2 ≤ F.val i ^ 2 := by simpa using pow_le_pow_left₀ hr hi 2
    have h3 := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right h2 (sq_nonneg (F.e i x))).trans h1) (abs_nonneg (F.val i))
    rw [mul_left_comm]
    refine h3.trans_eq ?_
    rw [← mul_avg]
    exact avg_congr fun _ _ => mul_left_comm _ _ _
  · simp

theorem g_estimate (h : Bounds w T) (hm : Majorant w C ε T) (hr : 0 ≤ r)
    (he : 2 * ε ≤ r ^ 2) :
    r ^ 4 * dot w univ (F.g r) (F.g r) ≤ 2 * C * F.energy r ^ 2 := by
  have h1 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ form w T univ univ (F.g r) (F.g r) := by
    rw [form_step, dot, dot, ← mul_avg]
    apply avg_le h.hw
    intro x _
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (F.g_lower h hr x) (F.g_nn _ _)
  have h2 := h1.trans (hm.weighted h.hw _ (F.g_nn _))
  have h3 : r ^ 2 * dot w univ (F.g r) (F.g r) ≤ 2 * C * avg w univ (F.g r) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right he (dot_nonneg h.hw univ (F.g r))]
  have h4 := pow_le_pow_left₀ (mul_nonneg hr (avg_nonneg h.hw (fun _ _ => F.g_nn r _)))
    (F.g_mean_le r) 2
  linarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg r),
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hm.nonneg)]

theorem keep_pair (r : ℝ) :
    total w (fun x y => T x y * diag F.e (F.keep r) x y) univ univ = F.energy r := by
  rw [total_diag_prod]
  apply sum_congr rfl
  intro i _
  rw [F.eig_form]
  unfold keep
  split <;> ring

theorem energy_estimate (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (r : ℝ) :
    F.energy r ^ 2 ≤ 2 * (C * F.energy r + ε * dot w univ (F.g r) (F.g r)) := by
  let J := diag F.e (F.keep r)
  have hp : ∀ x ∈ (univ : Finset α), ∀ y ∈ (univ : Finset α), 0 ≤ T x y * J x y ^ 2 :=
    fun _ _ _ _ => mul_nonneg (h.nonneg _ _) (sq_nonneg _)
  have hc := total_cauchy (T := fun x y => T x y * J x y) (F := T) h.hw
    (fun _ _ _ _ => h.nonneg _ _) hp (fun _ _ _ _ => by ring_nf; exact le_rfl)
  have hm' : total w T univ univ ≤ 2 := (h.edges_mass univ univ).trans hm
  have hj := hcomp.diag_sq h.hw F.e (F.keep r)
  rw [F.diag_sq] at hj
  rw [← F.keep_pair r]
  conv_rhs => rw [F.keep_pair r]
  exact hc.trans (mul_le_mul hm' hj (total_nonneg h.hw hp) (by norm_num))

/-- Uniform trace bound for the kernel of the truncated square. -/
theorem energy_le (h : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hr : 0 < r)
    (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4) :
    F.energy r ≤ 4 * C := by
  have h1 := F.g_estimate h hcomp hr.le he
  have h2 : 4 * ε * dot w univ (F.g r) (F.g r) ≤ F.energy r ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hr 4)
    linarith [mul_le_mul_of_nonneg_left h1 hcomp.eps,
      mul_le_mul_of_nonneg_right he' (sq_nonneg (F.energy r))]
  have h3 := F.energy_estimate h hcomp hm r
  by_contra! h4
  have hp : 0 < F.energy r := lt_trans (by linarith [hcomp.Cpos]) h4
  linarith [mul_lt_mul_of_pos_right h4 hp]

end Frame

end Chowla.Paths
