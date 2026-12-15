module

public import Chowla.Paths.Tail
public import Chowla.Paths.Reach

/-! # Detection of four-step paths by the normalized square of a truncated kernel -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] {w r C ε h κ L : ℝ}
  {T : α → α → ℝ} (F : Frame w T)

/-- This normalization avoids a bound on the largest diagonal entry. -/
def ratio (r : ℝ) (x y : α) : ℝ :=
  F.K r x y ^ 2 / (F.a r x * F.a r y)

theorem ratio_nn (r : ℝ) (x y : α) : 0 ≤ F.ratio r x y :=
  div_nonneg (sq_nonneg _) (mul_nonneg (F.a_pos _ _).le (F.a_pos _ _).le)

theorem ratio_le (r : ℝ) (x y : α) : F.ratio r x y ≤ 1 :=
  (div_le_one (mul_pos (F.a_pos _ _) (F.a_pos _ _))).mpr (F.K_sq _ _ _)

theorem ratio_symm (r : ℝ) (x y : α) : F.ratio r x y = F.ratio r y x := by
  rw [ratio, ratio, F.K_symm r x y, mul_comm (F.a r x)]

def threshold (r h : ℝ) (A : Finset α) (x y : α) : ℝ :=
  if x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y then 1 else 0

theorem relation (r h : ℝ) (A : Finset α) : Relation (F.threshold r h A) A where
  symm x y := by
    simp only [threshold, F.ratio_symm r x y, and_left_comm]
  bits x y := by unfold threshold; split <;> simp
  support x y hxy := by
    unfold threshold at hxy
    split at hxy
    · exact (by assumption : x ∈ A ∧ y ∈ A ∧ h ≤ F.ratio r x y).1
    · simp at hxy

theorem detects (ht : Bounds w T) (r h : ℝ) (A : Finset α) :
    Detects w T (F.threshold r h A) h (r ^ 2 * F.energy r) := by
  intro s t
  have hd (x y : α) : h * F.threshold r h A x y ≤ F.ratio r x y := by
    unfold threshold
    split
    · rename_i hi
      simpa using hi.2.2
    · simpa using F.ratio_nn r x y
  have hr (x y : α) : F.ratio r x y ≤ two w T x y +
      (F.K r x y - two w T x y) * (F.K r x y / (F.a r x * F.a r y)) := by
    have hl : F.K r x y / (F.a r x * F.a r y) ≤ 1 :=
      (div_le_one (mul_pos (F.a_pos r x) (F.a_pos r y))).mpr (F.K_le r x y)
    have hc := mul_le_of_le_one_right (ht.two.nonneg x y) hl
    rw [ratio, sq, mul_div_assoc, sub_mul]
    linarith
  change h * total w (F.threshold r h A) s t ≤ total w (two w T) s t + _
  rw [← mul_total]
  refine le_trans ?_ (add_le_add le_rfl (F.tail_weighted ht.hw r s t))
  rw [← total_add]
  exact edges_le ht.hw fun x _ y _ => (hd x y).trans (hr x y)

theorem ratio_cauchy (hw : 0 ≤ w) (r : ℝ) (A : Finset α) :
    edges w (F.K r) A A ^ 2 ≤ edges w (F.ratio r) A A * (avg w A (F.a r)) ^ 2 := by
  rw [sq (avg _ _ _), ← total_prod]
  apply total_cauchy hw
  · exact fun _ _ _ _ => F.ratio_nn _ _ _
  · exact fun _ _ _ _ => (mul_pos (F.a_pos _ _) (F.a_pos _ _)).le
  · intro x _ y _
    rw [ratio, div_mul_cancel₀ _ (mul_pos (F.a_pos r x) (F.a_pos r y)).ne']

theorem ratio_threshold (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (r : ℝ) (hh : 0 ≤ h) (A : Finset α) :
    edges w (F.ratio r) A A ≤ edges w (F.threshold r h A) univ univ + 4 * h := by
  have h1 : total w (F.ratio r) A A ≤
      total w (fun x y => F.threshold r h A x y + h) A A := by
    apply edges_le hw
    intro x hx y hy
    unfold threshold
    split
    · exact (F.ratio_le r x y).trans (le_add_of_nonneg_right hh)
    · rename_i hn
      have hh' : ¬ h ≤ F.ratio r x y := fun hh' => hn ⟨hx, hy, hh'⟩
      simpa using (lt_of_not_ge hh').le
  rw [total_add w A A _ (fun _ _ => h), total_const] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · have hd := F.relation r h A
    exact (avg_mono hw (subset_univ A) fun _ _ => hd.deg_nn hw _ A).trans
      (avg_le hw fun x _ => avg_mono hw (subset_univ A) fun _ _ => hd.nonneg _ _)
  · have hA := (mass_mono hw (subset_univ A)).trans hm
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [mass_nonneg hw A]) hh

theorem threshold_dense (hw : 0 ≤ w) (hm : mass w (univ : Finset α) ≤ 2)
    (hc : 1 ≤ C) (hh : 0 ≤ h) (hE : F.energy r ≤ 4 * C) (A : Finset α)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2) :
    4 * κ ≤ edges w (F.threshold r h A) univ univ := by
  have hc' := hL.trans (F.K_mass r A)
  have hl' := (pow_le_pow_left₀ hl hc' 2).trans (F.ratio_cauchy hw r A)
  have ha : avg w A (F.a r) ≤ 2 + 4 * C := by
    refine (avg_mono hw (subset_univ A) (fun x _ => (F.a_pos r x).le)).trans ?_
    rw [F.mean_a]
    exact add_le_add hm hE
  have hb := pow_le_pow_left₀ (avg_nonneg hw fun x _ => (F.a_pos r x).le) ha 2
  have hd := mul_le_mul (F.ratio_threshold hw hm r hh A) hb (sq_nonneg _)
    ((total_nonneg (T := F.ratio r) (s := A) (t := A) hw fun _ _ _ _ => F.ratio_nn _ _ _).trans
      (F.ratio_threshold hw hm r hh A))
  have hf := le_of_mul_le_mul_right ((hk.trans hl').trans hd)
    (sq_pos_of_pos (by linarith : 0 < 2 + 4 * C))
  linarith

include F in
/-- The spectral estimate and the column argument combined, including explicit
numerical requirements on the comparison and rectangle errors. -/
theorem paths (ht : Bounds w T) (hcomp : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (A : Finset α)
    (hr : 0 < r) (he : 2 * ε ≤ r ^ 2) (he' : 8 * C * ε ≤ r ^ 4)
    (hl : 0 ≤ L) (hL : L ≤ edges w (two w T) A A - r ^ 2 * mass w A)
    (hk : 0 < κ) (hh : 0 ≤ h)
    (hd : (4 * κ + 4 * h) * (2 + 4 * C) ^ 2 ≤ L ^ 2)
    {σ v : ℝ} (hs : 0 < σ) (hv : 0 ≤ v) (hvs : 100 * v ≤ κ * σ ^ 2)
    (he'' : 64 * C * r ^ 2 ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  have hE := F.energy_le ht hcomp hm hr he he'
  have he3 : 16 * (r ^ 2 * F.energy r) ≤ h * v * σ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hE (sq_nonneg r)]
  exact four_step_of_detects ht hm (F.relation r h A) (F.detects ht r h A)
    (F.threshold_dense ht.hw hm hcomp.Cpos hh hE A hl hL hd) hk hs hv hh hvs he3

end Chowla.Paths.Frame
