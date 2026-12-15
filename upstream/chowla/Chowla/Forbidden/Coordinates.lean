module

public import Chowla.Subdirect.RealForm
public import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget
public import OAI.Combinatorics.Progressions.Estimates.RationalPowerHeight

/-! # A horizontal functional on slow and rational coefficient arrays -/

@[expose] public section
noncomputable section
open Finset Module OAI.Erdos3 Real Chowla.Subdirect
open scoped TensorProduct
namespace Chowla.Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d m : ℕ} {p r W B : ℝ}
  (e : Basis (Fin d) ℚ L) (χ : L →ₗ[ℚ] ℚ) (x : ℝ ⊗[ℚ] L)

theorem repr_form :
    realForm χ x = ∑ j, (e.baseChange ℝ).repr x j * (χ (e j):ℝ) := by
  conv_lhs => rw [← (e.baseChange ℝ).sum_repr x]
  simp only [map_sum,map_smul,smul_eq_mul,Basis.baseChange_apply,realForm_tmul,one_mul]

theorem denominator (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r) :
    (arrayDenominator (fun j => χ (e j)):ℝ) ≤ exp (d*r) := by
  rw [arrayDenominator,Nat.cast_prod,Real.exp_nat_mul]
  calc
    _ ≤ ∏ _j : Fin d, exp r := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun j _ =>
      ((rationalLogHeight_le_iff _ _).mp (hr j)).2
    _ = _ := by simp

theorem form_grid (hm : 0 < m)
    (hx : ∀ j, ∃ a : ℤ, (e.baseChange ℝ).repr x j = (a:ℝ) / m) :
    ∃ a : ℤ, ((m * arrayDenominator (fun j => χ (e j)) : ℕ) : ℝ) * realForm χ x = a := by
  choose z hz using hx
  let v (j : Fin d) := χ (e j)
  refine ⟨∑ j, z j * clearedArray v j,?_⟩
  rw [repr_form e,Nat.cast_mul,mul_sum,Int.cast_sum]
  refine sum_congr rfl fun j _ => ?_
  have he : (clearedArray v j : ℝ) = (arrayDenominator v : ℝ) * (v j:ℝ) := by
    simpa using congrArg (fun q : ℚ => (q:ℝ)) (clearedArray_cast v j)
  rw [Int.cast_mul,he,hz]
  dsimp only [v]
  have hm' : (m:ℝ) ≠ 0 := by positivity
  field_simp

theorem form_slow (hr : ∀ j, rationalLogHeight (χ (e j)) ≤ r)
    (hw : 0 ≤ W)
    (hx : ∀ j, |(e.baseChange ℝ).repr x j| * W ≤ exp p) :
    |realForm χ x| * W ≤ d * (exp p * exp r) := by
  rw [repr_form e]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) hw).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _j : Fin d, exp p * exp r := by
      refine sum_le_sum fun j _ => ?_
      have hc : |(χ (e j):ℝ)| ≤ exp r := by
        let q := χ (e j)
        have hden : 1 ≤ (q.den:ℝ) := by exact_mod_cast q.den_pos
        have hnum : |(q.num:ℝ)| ≤ exp r := by
          simpa using ((rationalLogHeight_le_iff _ _).mp (hr j)).1
        change |(q:ℝ)| ≤ exp r
        rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg q.den : (0:ℝ) ≤ q.den)]
        exact (div_le_self (abs_nonneg _) hden).trans hnum
      rw [abs_mul,mul_right_comm]
      exact mul_le_mul (hx j) hc (abs_nonneg _) (exp_nonneg _)
    _ = _ := by simp

def terms (s : ℕ) : ℕ := (s+1)*2^s

def loss (s : ℕ) (p : ℝ) : ℝ :=
  (p + p*(p+2)^30) + (terms s + p + p + (p+2)^30)

theorem loss_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → loss s p ≤ (p+C)^C := by
  let X : Polynomial ℕ := Polynomial.X
  let R : Polynomial ℕ := (X + Polynomial.C 2)^30
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((X + X*R) + (Polynomial.C (terms s) + X + X + R))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [loss,X,R,Polynomial.eval₂_pow] using h p hp

lemma loss_controls {p : ℝ} {d : ℕ} {M : ℝ} (s : ℕ) (hp : 0 ≤ p)
    (hd : (d:ℝ) ≤ p)
    (hm : M ≤ exp p * exp (d*(p+2)^30)) :
    M ≤ exp (loss s p) ∧
    M * (terms s * (d*(exp p * exp ((p+2)^30)))) ≤ exp (loss s p) := by
  have hr : 0 ≤ (p+2)^30 := by positivity
  have hM' : M ≤ exp (p+p*(p+2)^30) := by
    rw [exp_add]
    exact hm.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hd hr)) (exp_nonneg _))
  have ht : (terms s:ℝ) ≤ exp (terms s) := by linarith [Real.add_one_le_exp (terms s)]
  have hd' : (d:ℝ) ≤ exp p := hd.trans (by linarith [Real.add_one_le_exp p])
  constructor
  · exact hM'.trans (exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)))
  rw [loss,exp_add]
  refine mul_le_mul hM' ?_ (by positivity) (exp_nonneg _)
  calc
    _ ≤ exp (terms s) * (exp p * (exp p * exp ((p+2)^30))) :=
      mul_le_mul ht (mul_le_mul_of_nonneg_right hd' (by positivity)) (by positivity) (exp_nonneg _)
    _ = _ := by simp only [exp_add,mul_assoc]

lemma doubled {Q t : ℝ} {q b u h : ℕ} (hQ : 0 < Q) (hq : Q ≤ (q:ℝ))
    (hb : u ≤ q*b) (hu : q*b < u+h)
    (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) : |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' : 0 < (q:ℝ) := hQ.trans_le hq
  have hb' : (u:ℝ) ≤ (q:ℝ)*b := by exact_mod_cast hb
  have hu' : (q:ℝ)*b < (u:ℝ)+h := by exact_mod_cast hu
  have hs : |(u:ℝ)/q - b| ≤ (h:ℝ)/Q := by
    rw [show (u:ℝ)/q - b = ((u:ℝ)-(q:ℝ)*b)/q by field_simp,
      abs_div,abs_of_pos hq',abs_of_nonpos (sub_nonpos.mpr hb')]
    exact (div_le_div_of_nonneg_right (by linarith : -((u:ℝ)-(q:ℝ)*b) ≤ h) hq'.le).trans
      (div_le_div_of_nonneg_left (by positivity) hQ hq)
  rw [two_mul]
  exact (abs_sub_le t ((u:ℝ)/q) b).trans (add_le_add ht hs)

end Chowla.Forbidden
