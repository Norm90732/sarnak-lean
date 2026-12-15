module

public import Chowla.Vertical.Abelian
public import Chowla.Vertical.Drop
public import Chowla.Vertical.Dichotomy
import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform vertical reduction at polynomial logarithmic cost -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff


open RationalFilteredNilmanifold LocalLift

def kernelCost (p : ℝ) := (frequencyCost ((p+4)^14) + 4)^4

theorem kernelCost_ge {p : ℝ} (hp : 1 ≤ p) : modeCost ((p+4)^14) ≤ kernelCost p := by
  let a := (p+4)^14
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : modeCost a ≤ frequencyCost a := (le_add_of_nonneg_right ha).trans
    (le_add_of_nonneg_right (sq_nonneg a))
  have hf := ha.trans ((modeCost_ge ha).trans hm)
  exact hm.trans ((show frequencyCost a ≤ frequencyCost a + 4 by linarith).trans
    (le_self_pow₀ (by linarith : 1 ≤ frequencyCost a + 4) (by decide)))

theorem reduction_bound (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → dropCost s (kernelCost p) ≤ (p+C)^C := by
  let a : Polynomial ℕ := (Polynomial.X + 4)^14
  let b := a^2 + 3*a + 4
  let c := a + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4
  let f := c + a + a^2
  let g := (f + 4)^4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((((g+3)^51+2)^9 + 2) ^ dropExponent s)
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [dropCost,quotientHeight,kernelCost,frequencyCost,modeCost,a,b,c,f,g,
    Polynomial.eval₂_pow] using h p hp

/-- The terminal trichotomy. The cost is independent of ambient dimension,
the central basis, the number of blocks and the observable list. -/
theorem reduction (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Reduction s C := by
  obtain ⟨C,hC,hcost⟩ := reduction_bound s
  refine ⟨C,hC,?_⟩
  intro d G D p hp hd hy hG h
  let a := (p+4)^14
  have hpa : p ≤ a :=
    (show p ≤ p+4 by linarith).trans (le_self_pow₀ (by linarith : 1 ≤ p+4) (by decide))
  have hp₀ := zero_le_one.trans hp
  have hak : a ≤ kernelCost p := (modeCost_ge (hp₀.trans hpa)).trans (kernelCost_ge hp)
  have hpk := hpa.trans hak
  have hk₀ := hp₀.trans hpk
  have hcost' := hcost p hp₀
  have hkq := ((quotientHeight_ge hk₀).trans (dropCost_ge s hk₀)).trans hcost'
  by_cases hcomm : ∀ x y : G.L, ⁅x,y⁆ = 0
  · exact Or.inl (many_abelian hd hy (many_mono h hpa) (hp.trans hpa)
      (GeometryComplexityLE.mono G.model hG hpa) hcomm ((kernelCost_ge hp).trans hkq))
  rcases many_central hd hy h hp hG hcomm (q:=kernelCost p) le_rfl with
    ⟨v,hv,hz,hb,hm⟩ | ⟨hr,hm⟩
  · exact Or.inr (Or.inl (many_drop v hv hz hk₀
      (GeometryComplexityLE.mono G.model hG hpk) hb hm hcost'))
  · refine Or.inr (Or.inr ⟨hcomm,hr,(hm.mono (exp_le_exp.mpr hkq)).map ?_⟩)
    rintro u f _ ⟨t,ht,ht'⟩
    exact ⟨t,ht.mono hkq,ht'⟩

end Chowla.Vertical

