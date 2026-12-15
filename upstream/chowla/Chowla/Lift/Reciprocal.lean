module

public import Chowla.Lift.Transport
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Reciprocal positions from a large real residual -/

@[expose] public section

namespace Chowla.Lift

noncomputable section
variable {α : Type*} {Y Q u ε D A : ℝ} {d : ℕ} {X ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {x y : α}

/-- Inverting a positive power when one argument is bounded away from zero. -/
theorem inverse_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (hd : 0 < d) :
    |a - b| ≤ |a^d - b^d| := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hb0 := zero_le_one.trans hb
  rw [pow_succ, pow_succ]
  have h1 := one_le_pow₀ hb (n := d)
  rcases le_total a b with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    refine le_trans ?_ (neg_le_abs _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_abs_self _)
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb0 h d) ha
    linarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h)]

theorem inverse_pow_quarter {a b : ℝ} (ha : 0 ≤ a) (hb : 1/4 ≤ b) (hd : 0 < d) :
    |a - b| ≤ 4^d * |a^d - b^d| := by
  have h := inverse_pow (by positivity : 0 ≤ 4*a) (by linarith : 1 ≤ 4*b) hd
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4),
    mul_pow, mul_pow, ← mul_sub, abs_mul (4^d : ℝ), abs_of_pos (by positivity : 0 < (4:ℝ)^d)] at h
  linarith [abs_nonneg (a-b)]

def width (d : ℕ) : ℝ := 2 * (2 * cost d)^5

theorem width_pos (d : ℕ) : 0 < width d := by unfold width cost; positivity

/-- At large center, the relative error of the weighted residual
is on the scale of one unit of vertex separation. -/
theorem relative_error (hY : 0 < Y) (hu : Y * D < |u|) (hD : 0 ≤ D)
    {z : ℝ} (he : |z-u| ≤ radius d Y D u 5) :
    |z/u - 1| ≤ width d / Y := by
  have hu0 := (mul_nonneg hY.le hD).trans_lt hu
  have hune := abs_pos.mp hu0
  have hh : D ≤ |u|/Y := (le_div_iff₀' hY).mpr hu.le
  rw [div_sub_one hune, abs_div, div_le_iff₀ hu0]
  apply he.trans
  unfold radius width
  calc
    _ ≤ (2 * cost d)^5 * (|u|/Y + |u|/Y) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by unfold cost; positivity)
    _ = _ := by ring

/-- The d-th root is taken after dividing by the center. The two signs
of the center are treated identically. -/
def normalized (X ρ : α → ℝ) (Y u : ℝ) (d : ℕ) (x : α) : ℝ :=
  (Y / X x) * ((weight X ρ Y d x / u) ^ ((d:ℝ)⁻¹))

theorem Positions.normalized_facts (h : Positions E X P Y Q) (hd : 0 < d)
    (hlarge : 2 * width d ≤ Y)
    (herr : |weight X ρ Y d x / u - 1| ≤ width d / Y) :
    (normalized X ρ Y u d x)^d = ρ x/u ∧
    1/4 ≤ normalized X ρ Y u d x ∧ normalized X ρ Y u d x ≤ 2 ∧
    |Y * normalized X ρ Y u d x - Y^2 / X x| ≤ width d := by
  let a := weight X ρ Y d x / u
  let w := a ^ ((d:ℝ)⁻¹)
  have hY := h.ypos
  have hx := h.xpos x
  have hh : width d / Y ≤ 1/2 := (div_le_iff₀ hY).mpr (by linarith)
  have ha : 0 ≤ a := by dsimp [a]; linarith [(abs_le.mp herr).1]
  have hw : 0 ≤ w := Real.rpow_nonneg ha _
  have hp : w^d = a := Real.rpow_inv_natCast_pow ha hd.ne'
  have hdist : |w-1| ≤ width d / Y := by
    have h1 := inverse_pow hw (le_refl 1) hd
    rw [hp,one_pow] at h1
    exact h1.trans herr
  have hw1 : 1/2 ≤ w := by linarith [(abs_le.mp hdist).1]
  have hw2 : w ≤ 2 := by linarith [(abs_le.mp hdist).2]
  have hr1 : 1/2 ≤ Y / X x := (le_div_iff₀ hx).mpr (by linarith [(h.scale x).2])
  have hr2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  change (Y / X x * w)^d = _ ∧ 1/4 ≤ Y / X x * w ∧ Y / X x * w ≤ 2 ∧
      |Y * (Y / X x * w) - Y^2 / X x| ≤ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_pow, hp]
    dsimp [a,weight]
    rw [div_pow, div_pow]
    field_simp
  · exact (by norm_num : (1:ℝ)/4 = 1/2*(1/2)).le.trans
      (mul_le_mul hr1 hw1 (by norm_num) (by positivity))
  · exact (mul_le_of_le_one_left hw hr2).trans hw2
  · rw [show Y * (Y / X x * w) - Y^2 / X x = Y * (Y / X x * (w-1)) by ring,
      abs_mul, abs_mul, abs_of_pos hY, abs_of_pos (by positivity : 0 < Y/X x)]
    exact (le_div_iff₀' hY).mp
      ((mul_le_of_le_one_left (abs_nonneg _) hr2).trans hdist)

/-- The edge is now read with the primes interchanged. -/
theorem Positions.normalized_edge (h : Positions E X P Y Q)
    {p q : ℕ} (he : (p,q) ∈ E x y) (hd : 0 < d)
    (hx : (normalized X ρ Y u d x)^d = ρ x/u)
    (hy : (normalized X ρ Y u d y)^d = ρ y/u)
    (hx1 : 1/4 ≤ normalized X ρ Y u d x) (hy1 : 1/4 ≤ normalized X ρ Y u d y)
    (hρ : |(q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y| ≤ ε) :
    |q * (Y * normalized X ρ Y u d x) - p * (Y * normalized X ρ Y u d y)| ≤
      (4^d * Y * (ε/Q^d) / |u|) * Q := by
  let a := normalized X ρ Y u d x
  let b := normalized X ρ Y u d y
  have hY := h.ypos
  have hQ := h.qpos
  have hp := (h.band _ (h.labels he).1).1
  have hp1 := (one_le_div hQ).mpr hp
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hb : 0 ≤ b := by dsimp [b]; linarith
  have hb' : 1/4 ≤ p/Q * b := hy1.trans (le_mul_of_one_le_left hb hp1)
  have h1 := inverse_pow_quarter (by positivity : 0 ≤ q/Q * a) hb' hd
  have heq : (q/Q * a)^d - (p/Q * b)^d =
      ((q:ℝ)^d * ρ x - (p:ℝ)^d * ρ y) / Q^d / u := by
    rw [mul_pow, mul_pow, div_pow, div_pow, hx, hy]
    ring
  rw [heq, abs_div, abs_div, abs_of_pos (pow_pos hQ d)] at h1
  change |q * (Y * a) - p * (Y * b)| ≤ _
  rw [show q * (Y * a) - p * (Y * b) = Y * Q * (q/Q*a - p/Q*b) by
    field_simp, abs_mul, abs_of_pos (by positivity : 0 < Y*Q)]
  calc
    _ ≤ Y*Q * (4^d * (ε/Q^d/|u|)) := by
      exact mul_le_mul_of_nonneg_left (h1.trans (by gcongr)) (by positivity)
    _ = _ := by ring

end
end Chowla.Lift
