module

public import Chowla.Lift.Stage

/-! # From a synchronized leading frequency to one lower degree -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f : α → ℝ[X]} {x : α → ℝ} {P : Finset ℕ} {k b : ℕ}
  {Y Q h L τ M : ℝ}

theorem descend_of_scalar (hp : Positions E x P Y Q)
    (hy : 12 ≤ Y) (hh : 0 < h) (hL : 0 < L) (hm : 1 ≤ M)
    (hf : ∀ r, (f r).natDegree ≤ k+1)
    (hc : Compatible E x f (k+1) 1 Q h L)
    (hb : 0 < b) (hle : (b:ℝ) ≤ M)
    (hτ : |τ| ≤ M * Y^((k+1)+1) * (L/h^(k+1)))
    (hs : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1))) :
    ∃ g a T, Descends S E x f g a k b Y Q h L M T := by
  classical
  have aux (r) : ∃ a : ℤ, r ∈ S →
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    by_cases h : r ∈ S
    · obtain ⟨a,ha⟩ := hs r h
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun hr => (h hr).elim⟩
  choose a ha using aux
  let T := drift k τ h
  let e := fun r => (f r).coeff (k+1) - ((a r:ℝ)/b + τ/(x r)^(k+1))
  let g := fun r => correction (k+1) (h*x r) T (e r)
  have hg (r) : (g r).natDegree ≤ k+1 := correction_degree _ _ _ _
  have hT : |T| ≤ ((k+1:ℕ):ℝ) * M * L * Y^((k+1)+1) := by
    rw [Nat.cast_succ]
    exact drift_bound hh hτ
  have he (r) (hr : r ∈ S) (t : ℝ) (ht : |t-h*x r| ≤ 6*h) :
      |(g r).eval t - T*Real.log (t/(h*x r))| ≤ localCost (k+1) * M * L :=
    correction_bound hh hy (hp.scale _).1 (zero_lt_one.trans_le hm) hL hT (ha r hr) ht
  obtain ⟨h1,h2⟩ := price_scale (k+1) hm
  refine ⟨g,a,T,hb,hle,hT.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hL.le) (pow_nonneg hp.ypos.le _)),?_,
    compatible_reduced hp hy hh hL hm hle hc hg he a,?_⟩
  · apply reduced_degree hf hg
    intro r _
    unfold g T e
    rw [correction_top _ _ _ hh (hp.xpos r)]
    field_simp
    ring
  exact fun r hr t ht => (he r hr t ht).trans (mul_le_mul_of_nonneg_right h2 hL.le)

end Poly
end
end Chowla.Lift
