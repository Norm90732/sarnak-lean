module

public import Chowla.Paths.Trace

/-! # The truncated two-step kernel on arbitrary rectangles -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w r : ℝ} {T : α → α → ℝ}

theorem dot_mono (hw : 0 ≤ w) {s t : Finset α} (hs : s ⊆ t) (f : α → ℝ) :
    dot w s f f ≤ dot w t f f :=
  avg_mono hw hs fun _ _ => mul_self_nonneg _

theorem dot_sq_unit (w : ℝ) (s : Finset α) :
    dot w s (fun _ => 1) (fun _ => 1) = mass w s := by simp [dot]

namespace Frame
variable [Fintype α] [DecidableEq α] (F : Frame w T)

def K (r : ℝ) := diag F.e (fun i => F.keep r i ^ 2)

def a (r : ℝ) (x : α) := 1 + F.K r x x

theorem K_symm (r : ℝ) (x y : α) : F.K r x y = F.K r y x := diag_symm _ _ _ _

theorem trace_K (r : ℝ) : avg w univ (fun x => F.K r x x) = F.energy r :=
  F.diag_trace _

theorem mean_a (r : ℝ) :
    avg w univ (F.a r) = mass w (univ : Finset α) + F.energy r := by
  unfold a
  rw [avg_add, avg_const, mul_one, F.trace_K]

theorem K_diag (r : ℝ) (x : α) : 0 ≤ F.K r x x :=
  sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)

theorem a_ge (r : ℝ) (x : α) : 1 ≤ F.a r x := le_add_of_nonneg_right (F.K_diag r x)

theorem a_pos (r : ℝ) (x : α) : 0 < F.a r x := zero_lt_one.trans_le (F.a_ge r x)

theorem K_sq (r : ℝ) (x y : α) : F.K r x y ^ 2 ≤ F.a r x * F.a r y := by
  refine le_trans (b := F.K r x x * F.K r y y) ?_
    (mul_le_mul (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one)
      (F.K_diag _ y) (F.a_pos _ x).le)
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · exact fun _ _ => mul_nonneg (sq_nonneg _) (mul_self_nonneg _)
  · intro i _
    exact le_of_eq (by ring)

theorem K_le (r : ℝ) (x y : α) : F.K r x y ≤ F.a r x * F.a r y := by
  have hp := one_le_mul_of_one_le_of_one_le (F.a_ge r x) (F.a_ge r y)
  nlinarith [F.K_sq r x y]

theorem parseval_set (s : Finset α) (f : α → ℝ) :
    ∑ i, dot w s (F.e i) f ^ 2 = dot w s f f := by
  have h := F.parseval (fun x => ind s x * f x) (fun x => ind s x * f x)
  rw [dot_ind_self] at h
  simpa only [dot_ind_mul, sq] using h

theorem tail_eq (r : ℝ) :
    (fun x y => two w T x y - F.K r x y) =
      diag F.e (fun i => F.val i ^ 2 - F.keep r i ^ 2) := by
  rw [F.two_eq]
  funext x y
  simp only [K, diag, sub_mul, sum_sub_distrib]

theorem tail_coef (r : ℝ) (i : α) :
    |F.val i ^ 2 - F.keep r i ^ 2| ≤ r ^ 2 := by
  unfold keep
  split
  · simpa using sq_nonneg r
  · rename_i hi
    have h := pow_le_pow_left₀ (abs_nonneg (F.val i)) (le_of_not_ge hi) 2
    simpa only [zero_pow (by decide : 2 ≠ 0), sub_zero, abs_of_nonneg (sq_nonneg (F.val i)),
      sq_abs] using h

/-- The estimate also applies to signed integrands on disjoint subsets. -/
theorem tail_form (r : ℝ) (s t : Finset α) (f g : α → ℝ) :
    |form w (fun x y => two w T x y - F.K r x y) s t f g| ≤
      r ^ 2 / 2 * (dot w s f f + dot w t g g) := by
  rw [F.tail_eq, form_diag, ← F.parseval_set s f, ← F.parseval_set t g, ← sum_add_distrib,
    mul_sum]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro i _
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_right (F.tail_coef r i) (abs_nonneg _)).trans ?_
  generalize dot w s (F.e i) f = b
  generalize dot w t (F.e i) g = c
  have he : |b * c| ≤ (b ^ 2 + c ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (b + c), sq_nonneg (b - c)]
  linarith [mul_le_mul_of_nonneg_left he (sq_nonneg r)]

theorem K_mass (r : ℝ) (s : Finset α) :
    edges w (two w T) s s - r ^ 2 * mass w s ≤ edges w (F.K r) s s := by
  have h := F.tail_form r s s (fun _ => 1) (fun _ => 1)
  rw [form_sub, form_ones, form_ones, dot_sq_unit] at h
  linarith [(le_abs_self _).trans h]

theorem dot_div_a (hw : 0 ≤ w) (r : ℝ) (i : α) (s : Finset α) :
    dot w s (fun x => F.e i x / F.a r x) (fun x => F.e i x / F.a r x) ≤ 1 := by
  refine le_trans ?_ ((dot_mono hw (subset_univ s) (F.e i)).trans_eq (F.unit _))
  apply avg_le hw
  intro x _
  rw [div_mul_div_comm]
  exact div_le_self (mul_self_nonneg _) (one_le_mul_of_one_le_of_one_le (F.a_ge _ _) (F.a_ge _ _))

theorem tail_weighted (hw : 0 ≤ w) (r : ℝ) (s t : Finset α) :
    total w (fun x y => (F.K r x y - two w T x y) *
      (F.K r x y / (F.a r x * F.a r y))) s t ≤ r ^ 2 * F.energy r := by
  let u := fun i x => F.e i x / F.a r x
  let c := fun i => F.keep r i ^ 2
  have hdiag (x y : α) : F.K r x y / (F.a r x * F.a r y) = diag u c x y := by
    unfold K diag
    rw [div_eq_mul_inv, Finset.sum_mul]
    apply sum_congr rfl
    intro i _
    unfold u c
    rw [div_mul_div_comm, ← mul_div_assoc, div_eq_mul_inv]
  simp_rw [hdiag]
  rw [total_diag_prod, energy, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm (r ^ 2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := F.tail_form r s t (u i) (u i)
  rw [form_sub] at ht ⊢
  have h1 : dot w s (u i) (u i) + dot w t (u i) (u i) ≤ 2 := by
    linarith [show dot w s (u i) (u i) ≤ 1 from F.dot_div_a hw r i s,
      show dot w t (u i) (u i) ≤ 1 from F.dot_div_a hw r i t]
  linarith [(abs_le.mp ht).1, mul_le_mul_of_nonneg_left h1 (sq_nonneg r)]

end Frame
end Chowla.Paths
