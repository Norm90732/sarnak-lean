module

public import Chowla.Forbidden.Coordinates
public import Chowla.Forbidden.Projection
public import Chowla.Terminal.Coordinate

/-! # Scalar slow bounds and common integral coefficients after projection -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open OAI.Erdos3.VectorPolynomial Real
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal StepDrop Pair PrimeTwist.Spectrum
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d m : ℕ} {G : Geometry s d} {χ : G.L →ₗ[ℚ] ℚ}
  {E V : JointPath G} {p r H : ℝ}

theorem value_grid (i : Bool) (χ : G.L →ₗ[ℚ] ℚ) (hm : 0 < m)
    (hV : (square G).filtration.PolynomialRationalGrid (square G).basis wt m V) :
    ∃ D : ℕ → ℤ, ∀ t : ℝ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) * value i χ V t =
        rightEval s D t := by
  have hc (n : ℕ) : ∃ a : ℤ,
      ((m * arrayDenominator (fun j => χ (G.model.basis j)):ℕ):ℝ) *
        component i χ (coefficients V.coord.val (Finsupp.single () n)) = a :=
    form_grid G.model.basis χ _ hm (fun j => proj_grid hm hV i j n)
  choose D hD using hc
  refine ⟨D,fun t => ?_⟩
  rw [value_sum,rightEval,coeffEval,mul_sum]
  exact sum_congr rfl fun n _ => by rw [← mul_assoc,hD]

theorem value_slow (i : Bool) (hH : 0 < H)
    (hr : ∀ j, rationalLogHeight (χ (G.model.basis j)) ≤ r)
    (hE : (square G).filtration.PolynomialSlowBound (square G).basis wt (fun _ => H)
      (exp p) E) {t : ℝ} (ht : |t| ≤ 2*H) :
    |value i χ E t| ≤ terms s * (d*(exp p * exp r)) := by
  let c (n : ℕ) := component i χ (coefficients E.coord.val (Finsupp.single () n))
  have hc (n : ℕ) : |c n| * H^n ≤ d*(exp p * exp r) :=
    form_slow G.model.basis χ _ hr (by positivity) (fun j => proj_slow hH hE i j n)
  rw [value_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _n ∈ range (s+1), d*(exp p * exp r)*2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul,abs_pow]
      have hpow : |t|^n ≤ H^n * 2^s := by
        calc
          _ ≤ (2*H)^n := pow_le_pow_left₀ (abs_nonneg _) ht _
          _ = H^n * 2^n := by rw [mul_pow,mul_comm]
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
            (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity)
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg (c n))).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hc n) (by positivity))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul,terms]; push_cast; ring

/-- On a projected edge with a horizontal annihilator, the cofactor
approximation has a common denominator. The bounds on its size and on
the error are independent of the edge scale and the position. -/
theorem aligned (s : ℕ) (hs : 1 ≤ s) : ∃ C : ℕ, 2 ≤ C ∧ AlignedBound s C := by
  obtain ⟨C,hC,hcost⟩ := loss_bound s
  refine ⟨C,hC,?_⟩
  intro d G u h b q Q p i T χ K g hp hd hQ hq hh hb hu hχ hr hk hS ha
  obtain ⟨E,B,V,m,he,hE,hm,hm',hV,hB⟩ := hS
  obtain ⟨V',hV',hv⟩ := translate_grid hV b i χ
  obtain ⟨D,hD⟩ := value_grid i χ hm hV'
  let M := m * arrayDenominator (fun j => χ (G.model.basis j))
  have hM : 0 < M := Nat.mul_pos hm (arrayDenominator_pos _)
  have hM' : (M:ℝ) ≤ exp p * exp (d*(p+2)^30) := by
    dsimp only [M]
    rw [Nat.cast_mul]
    exact mul_le_mul hm' (denominator G.model.basis χ hr) (Nat.cast_nonneg _) (exp_nonneg _)
  have hL := loss_controls s hp hd hM'
  have ht := exp_le_exp.mpr (hcost p hp)
  have hw : 0 < MarkedGraph.width h Q := by unfold MarkedGraph.width; positivity
  refine ⟨D,M,hM,hL.1.trans ht,?_⟩
  intro t ht'
  have ha' := decomposition hs hχ hk he hB ha t
  change |(M:ℝ) * orbit χ T ((q:ℝ)*t) - rightEval s D t| ≤ _
  have hD' : rightEval s D t = (M:ℝ)*value i χ V' t := (hD t).symm
  rw [ha',hv t,hD',mul_add,add_sub_cancel_right,abs_mul,abs_of_pos (Nat.cast_pos.mpr hM)]
  have he' := value_slow i hw hr hE (doubled hQ hq hb hu ht')
  exact (mul_le_mul_of_nonneg_left he' (Nat.cast_nonneg _)).trans (hL.2.trans ht)

end Chowla.Forbidden
