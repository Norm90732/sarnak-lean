module

public import Chowla.Clusters.Geometry

/-! # Uniqueness of the exceptional prime in a transport square -/

@[expose] public section
noncomputable section

open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ} {p q : ℕ} {u v : Pt α}

/-- A square with input coordinates x,x', output positions u,v, and
three controlled sides. The transport labels are p,q on each row. -/
def Corner (C : ℝ) (p : ℕ) (u v : Pt α) : Prop :=
  p ∈ F.P ∧ u.2 ∈ F.P ∧ v.2 ∈ F.P ∧
    ∃ q ∈ F.P, ∃ x x' : α, F.D C (x,p) (u.1,q) ∧
      F.D C (x',p) (v.1,q) ∧ F.D C (x,u.2) (x',v.2)

lemma corner_phase (h : F.Corner C p u v) :
    Near ((p : ℝ)^F.d * ((v.2 : ℝ)^F.d * F.φ u.1 - (u.2 : ℝ)^F.d * F.φ v.1))
      (F.err C) := by
  obtain ⟨_, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  have he := ((hxy.2.pow_mul q F.d).sub (hxu.2.pow_mul v.2 F.d)).add
    (hyv.2.pow_mul u.2 F.d)
  convert he.mono (η := F.err C) ?_ using 1
  · dsimp only
    ring
  · unfold err
    rw [← add_mul, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hxy.2.nonneg
    linarith only [F.power_le hu, F.power_le hv, F.power_le hq]

lemma corner_loc (h : F.Corner C p u v) :
    |F.loc u - F.loc v| ≤ (6*C)*F.Q := by
  obtain ⟨hp, hu, hv, q, hq, x, y, hxu, hyv, hxy⟩ := h
  let a := F.loc (x,u.2) - F.loc (y,v.2)
  let b := F.loc (x,p) - F.loc (u.1,q)
  let c := F.loc (y,p) - F.loc (v.1,q)
  have hC : 0 ≤ C*F.Q := (abs_nonneg _).trans hxu.1
  have hscaled (d : ℕ) (hd : d ∈ F.P) (z : ℝ) (hz : |z| ≤ C*F.Q) :
      |d * z| ≤ 2*F.Q * (C*F.Q) := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (F.band d hd).2 hz (abs_nonneg _) (by have := F.Qpos; positivity)
  have hid : (q : ℝ) * (F.loc u - F.loc v) = p*a - u.2*b + v.2*c := by
    unfold a b c loc
    dsimp only
    ring
  apply le_of_mul_le_mul_left _ F.Qpos
  calc
    _ ≤ (q : ℝ) * |F.loc u - F.loc v| :=
      mul_le_mul_of_nonneg_right (F.band q hq).1 (abs_nonneg _)
    _ = |(p : ℝ)*a - u.2*b + v.2*c| := by rw [← hid, abs_mul, Nat.abs_cast]
    _ ≤ |(p : ℝ)*a| + |(u.2 : ℝ)*b| + |(v.2 : ℝ)*c| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) + 2*F.Q * (C*F.Q) :=
      add_le_add (add_le_add (hscaled p hp a hxy.1) (hscaled _ hu b hxu.1))
        (hscaled _ hv c hyv.1)
    _ = _ := by ring

/-- The first label is unique if the fourth side fails the enlarged test. -/
theorem corner_unique (hs : F.Small C) (hC : 0 ≤ C)
    (h : F.Corner C p u v) (h' : F.Corner C q u v) (hbad : ¬ F.D (F.grow C) u v) :
    p = q := by
  by_contra hne
  exact hbad ⟨(F.corner_loc h).trans (mul_le_mul_of_nonneg_right (F.grow_ge hC) F.Qpos.le),
    F.cancel h.1 h'.1 hne hs hC (F.corner_phase h) (F.corner_phase h')⟩

end Chowla.Clusters.Frame
