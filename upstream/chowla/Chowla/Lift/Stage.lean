module

public import Chowla.Lift.Reduce
public import Chowla.Lift.Correction

/-! # Transferring edge hypotheses to one lower degree -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

def expense (d : ℕ) : ℝ :=
  10 + d + localCost d + 2 * interpolation d * localCost d

def price (d : ℕ) (M : ℝ) := expense d * M^2

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L T M : ℝ}

theorem expense_lb (d : ℕ) :
    10 ≤ expense d ∧ (d:ℝ) ≤ expense d ∧ localCost d ≤ expense d ∧
      1 + 2 * interpolation d * localCost d ≤ expense d := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hi) hf
  have hd := Nat.cast_nonneg (α := ℝ) d
  unfold expense
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

theorem price_ge (k : ℕ) (hm : 1 ≤ M) : 10*M ≤ price k M := by
  have hm0 := zero_le_one.trans hm
  exact (mul_le_mul (expense_lb k).1 (by nlinarith : M ≤ M^2) hm0
    ((by norm_num : (0:ℝ) ≤ 10).trans (expense_lb k).1))

theorem price_le (d : ℕ) (hm : 1 ≤ M) : M ≤ price d M :=
  (le_mul_of_one_le_left (zero_le_one.trans hm) (by norm_num : (1:ℝ) ≤ 10)).trans
    (price_ge _ hm)

theorem price_scale (d : ℕ) (hm : 1 ≤ M) :
    (d:ℝ) * M ≤ price d M ∧ localCost d * M ≤ price d M := by
  have hle : M ≤ M^2 := by nlinarith
  have h0 := zero_le_one.trans hm
  have he := (by norm_num : (0:ℝ) ≤ 10).trans (expense_lb d).1
  exact ⟨mul_le_mul (expense_lb d).2.1 hle h0 he,mul_le_mul (expense_lb d).2.2.1 hle h0 he⟩

theorem price_bound (d : ℕ) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M) (hL : 0 < L) :
    (b:ℝ) * (L + interpolation d * (2 * (localCost d * M * L))) ≤ price d M * L := by
  have hi := zero_lt_one.trans_le (interpolation_ge d)
  have hf := localCost_pos d
  have hm0 := zero_lt_one.trans_le hm
  calc
    _ ≤ M * (M*L + interpolation d * (2 * (localCost d * M * L))) :=
      mul_le_mul hb (add_le_add (le_mul_of_one_le_left hL.le hm) le_rfl)
        (by positivity) hm0.le
    _ = (1 + 2 * interpolation d * localCost d) * M^2 * L := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (expense_lb d).2.2.2 (sq_nonneg _)) hL.le

theorem compatible_reduced (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M) (hb : (b:ℝ) ≤ M)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hg : ∀ r, (g r).natDegree ≤ k+1)
    (he : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L)
    (a : α → ℤ) :
    Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L) := by
  intro u v p q huv
  obtain ⟨hu,hv,hpq⟩ := mem_induced.mp huv
  obtain ⟨m,h1,h2⟩ := hc hpq
  refine ⟨m,h1,?_⟩
  intro i hi hik
  have hik' := hik.trans (Nat.le_succ k)
  have h₁ := h2 i hi hik'
  have h₂ := error_edge hp hpq hy hh hg (he u hu) (he v hv) h1 hi hik'
  rw [Nat.cast_one,one_mul] at h₁ ⊢
  apply (reduced_near hu hv (k+1) b a h₁ h₂).mono
  rw [← add_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price_bound _ hm hb hL)
    (pow_nonneg (div_pos hp.qpos hh).le _)

/-- All algebraic and metric data for one step of degree descent. -/
structure Descends (S : Finset α) (E : Edges α) (x : α → ℝ) (f g : α → ℝ[X]) (a : α → ℤ)
    (k b : ℕ) (Y Q h L M T : ℝ) : Prop where
  bpos : 0 < b
  ble : (b:ℝ) ≤ M
  size : |T| ≤ price (k+1) M * L * Y^((k+1)+1)
  degree : ∀ r, (reduced S (k+1) b f g a r).natDegree ≤ k
  comparison : Compatible (induced E S) x (reduced S (k+1) b f g a) k 1 Q h (price (k+1) M * L)
  correction : ∀ r ∈ S, ∀ t : ℝ, |t-h*x r| ≤ 6*h →
    |(g r).eval t - T * Real.log (t/(h*x r))| ≤ price (k+1) M * L

end Poly
end
end Chowla.Lift
