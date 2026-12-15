module

public import Chowla.Paths.Design

/-! # A rectangular upper bound from the quadratic error estimate -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w ε C : ℝ} {E T : α → α → ℝ}

theorem form_add (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x + g x) (fun x => f x + g x) =
      form w E univ univ f f + form w E univ univ f g +
        (form w E univ univ g f + form w E univ univ g g) := by
  simp only [form, add_mul, mul_add, avg_add]
  ring

theorem form_diff (E : α → α → ℝ) (f g : α → ℝ) (w : ℝ) :
    form w E univ univ (fun x => f x - g x) (fun x => f x - g x) =
      form w E univ univ f f - form w E univ univ f g -
        (form w E univ univ g f - form w E univ univ g g) := by
  simp only [form, sub_mul, mul_sub, avg_sub]
  ring

theorem dot_parallelogram (f g : α → ℝ) (w : ℝ) :
    dot w univ (fun x => f x + g x) (fun x => f x + g x) +
      dot w univ (fun x => f x - g x) (fun x => f x - g x) =
      2 * (dot w univ f f + dot w univ g g) := by
  simp only [dot, add_mul, mul_add, sub_mul, mul_sub, avg_add, avg_sub]
  ring

/-- Polarization without a symmetry assumption on the error kernel. -/
theorem SmallForm.cross (he : SmallForm w ε E) (f g : α → ℝ) :
    form w E univ univ f g + form w E univ univ g f ≤
      ε * (dot w univ f f + dot w univ g g) := by
  have h1 := (abs_le.mp (he (fun x => f x + g x))).2
  have h2 := (abs_le.mp (he (fun x => f x - g x))).1
  rw [form_add] at h1
  rw [form_diff] at h2
  have h3 := congrArg (ε * ·) (dot_parallelogram f g w)
  linarith

theorem Majorant.rect (h : Majorant w C ε T) (ht : Bounds w T) (s t : Finset α) :
    edges w T s t ≤ C * mass w s * mass w t + ε * (mass w s + mass w t) / 2 := by
  classical
  obtain ⟨E,he,hs⟩ := h.error
  have hr := hs.cross (ind s) (ind t)
  rw [form_ind, form_ind, dot_ind, dot_ind] at hr
  have hb (a b : Finset α) :
      edges w T a b ≤ mass w a * (mass w b * C) + edges w E a b := by
    have hle : edges w T a b ≤ total w (fun x y => C + E x y) a b :=
      edges_le ht.hw fun _ _ _ _ => he _ _
    rw [total_add w a b (fun _ _ => C) E, total_const] at hle
    exact hle
  linarith [hb s t, hb t s, edges_swap ht.symm w s t]

end Chowla.Paths
