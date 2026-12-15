module

public import Chowla.Lift.Rigidity
public import Chowla.PrimeTwist.ChartCoordinates

/-! # Converting finite coefficient arrays to polynomials -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist.Spectrum

def series (d : ℕ) (v : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (d+1), C (v j) * X^j

variable {d i : ℕ} {v w : ℕ → ℝ}

theorem series_degree (d : ℕ) (v : ℕ → ℝ) : (series d v).natDegree ≤ d := by
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_le _ _).trans (by simpa using Nat.le_of_lt_succ (mem_range.mp hi))

theorem series_eval (d : ℕ) (v : ℕ → ℝ) (t : ℝ) :
    (series d v).eval t = coeffEval d v t := by simp [series,coeffEval,eval_finsetSum]

theorem series_coeff (hi : i ≤ d) (v : ℕ → ℝ) : (series d v).coeff i = v i := by
  rw [series,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (Nat.lt_succ_of_le hi))]
  · simp [coeff_C_mul]
  intro j _ hj
  simp [coeff_C_mul, coeff_X_pow, hj.symm]

theorem series_coeff_all (d : ℕ) (v : ℕ → ℝ) (i : ℕ) :
    (series d v).coeff i = if i ≤ d then v i else 0 := by
  split
  · exact series_coeff ‹_› _
  exact coeff_eq_zero_of_natDegree_lt ((series_degree _ _).trans_lt (by omega))

theorem series_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) : series d p.coeff = p := by
  ext i
  rw [series_coeff_all]
  split
  · rfl
  exact (coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega))).symm

theorem eval_of_coeff {p : ℝ[X]} (hp : p.natDegree ≤ d) (t : ℝ) :
    coeffEval d p.coeff t = p.eval t := by rw [← series_eval,series_of_coeff hp]

theorem compare_integer {a b : ℕ} {c R K : ℝ} (ha : 0 < a) (hb : 0 < b)
    (v w : ℕ → ℤ) (d : ℕ)
    (h : ∀ t : ℝ, |t-c| ≤ R →
      |coeffEval d (fun i => v i) (t/a) - coeffEval d (fun i => w i) (t/b)| ≤ K)
    (hr : ((a:ℝ)*b) * max 1 (interpolation d * K) < R) (hi : 0 < i) (hid : i ≤ d) :
    (v i : ℝ) * b^i = (w i : ℝ) * a^i := by
  let p := (series d (fun i => v i)).comp (C (a:ℝ)⁻¹ * X) -
    (series d (fun i => w i)).comp (C (b:ℝ)⁻¹ * X)
  have hp : p.natDegree ≤ d := (natDegree_sub_le _ _).trans (max_le
    ((dilation_degree _ _).trans (series_degree _ _))
    ((dilation_degree _ _).trans (series_degree _ _)))
  have he (j) (hj : j ≤ d) :
      p.coeff j * ((a:ℝ)*b)^j = (v j:ℝ)*b^j - (w j:ℝ)*a^j := by
    rw [show p = _ from rfl,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
      series_coeff hj,series_coeff hj,inv_pow,inv_pow,mul_pow]
    field_simp
  have hv (t : ℝ) (ht : |t-c| ≤ R) : |p.eval t| ≤ K := by
    simp only [p,eval_sub,eval_comp,eval_mul,eval_X,eval_C,series_eval]
    simpa only [div_eq_inv_mul] using h t ht
  have hc : ∀ j, 0 < j → j ≤ d → ∃ z : ℤ, p.coeff j * ((a:ℝ)*b)^j = z := by
    intro j _ hj
    rw [he j hj]
    exact ⟨v j*b^j - w j*a^j,by push_cast; rfl⟩
  have h0 := pos_coeff_zero hp (by positivity : 0 < (a:ℝ)*b) hc hv hr hi
  rw [← sub_eq_zero,← he i hid,h0,zero_mul]

end Poly
end
end Chowla.Lift
