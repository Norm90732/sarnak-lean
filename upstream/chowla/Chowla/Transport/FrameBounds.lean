module

public import Chowla.Transport.RationalMatrix
public import Chowla.Transport.Coordinates

/-! # Effective homogeneous chart bounds in the original basis -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

def chartHeight (d H : ℕ) := max H (rationalSolveHeight d H)

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q : ℕ} {N E : ℝ}

def realCoords (e : Basis ι ℚ L) (x : ℝ ⊗[ℚ] L) : ι → ℝ :=
  fun j => (e.baseChange ℝ).repr x j

namespace Frame

variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

lemma read_formula (x : ℝ ⊗[ℚ] L) (i : Active B.weight) :
    B.chart.read x i = ∑ j, realCoords e x j * (B.basis.repr (e j) i.val : ℝ) := by
  change (B.basis.baseChange ℝ).repr x i.val = _
  rw [← (B.basis.baseChange ℝ).sum_repr_mul_repr (e.baseChange ℝ)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Basis.baseChange_apply, Basis.baseChange_repr_tmul, Rat.smul_def, mul_one, mul_comm]
  rfl

omit [Fintype ι] in
lemma write_formula (z : Active B.weight → ℝ) (j : ι) :
    realCoords e (B.chart.write z) j = ∑ i, z i * (e.repr (B.basis i.val) j : ℝ) := by
  change (e.baseChange ℝ).repr (∑ i, z i • B.basis.baseChange ℝ i.val) j = _
  rw [map_sum, Finsupp.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul, Basis.baseChange_apply,
    Basis.baseChange_repr_tmul, Rat.smul_def, mul_one]

lemma read_height (hH : 1 ≤ H) (j : ι) (i : Active B.weight) :
    RationalHeightLE (B.basis.repr (e j) i.val) (chartHeight (Fintype.card ι) H) := by
  have h := inverse_basis_entries_height e B.basis hH B.height j i.val
  rw [← finrank_eq_card_basis B.basis, finrank_eq_card_basis e] at h
  exact h.mono (le_max_right _ _)

lemma read_smooth (hH : 1 ≤ H) (hN : 0 ≤ N) (hE : 0 ≤ E)
    {x : ℝ ⊗[ℚ] L} (hx : Smooth (fun _ => k) N E (realCoords e x)) :
    Smooth (fun _ => k) N
      (coordSmooth (Fintype.card ι) (chartHeight (Fintype.card ι) H) E) (B.chart.read x) :=
  matrix_smooth (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl hN hE hx

lemma read_grid (hH : 1 ≤ H) (hq : 0 < q)
    {x : ℝ ⊗[ℚ] L} (hx : OnGrid q (realCoords e x)) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) (chartHeight (Fintype.card ι) H) q ∧
      OnGrid r (B.chart.read x) :=
  matrix_grid (fun j (i : Active B.weight) => B.basis.repr (e j) i.val) (B.read_height hH)
    (B.read_formula x) le_rfl B.card (hH.trans (le_max_left _ _)) hq hx

lemma write_smooth (hN : 0 ≤ N) (hE : 0 ≤ E)
    {z : Active B.weight → ℝ} (hz : Smooth (fun _ => k) N E z) :
    Smooth (fun _ => k) N (coordSmooth (Fintype.card ι) H E)
      (realCoords e (B.chart.write z)) :=
  matrix_smooth (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card hN hE hz

lemma write_grid (hH : 1 ≤ H) (hq : 0 < q) {z : Active B.weight → ℝ}
    (hz : OnGrid q z) :
    ∃ r, 0 < r ∧ r ≤ coordGrid (Fintype.card ι) H q ∧
      OnGrid r (realCoords e (B.chart.write z)) :=
  matrix_grid (fun (i : Active B.weight) j => e.repr (B.basis i.val) j) (fun i => B.height i.val)
    (B.write_formula z) B.card le_rfl hH hq hz

end Frame
end Chowla.Transport
