module

public import Chowla.Vertical.Selection
public import Chowla.Vertical.Central
public import Chowla.Vertical.Test
import OAI.Combinatorics.Progressions.Polynomial.PolynomialDensityBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous central frequency extraction for separated blocks -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff


open NilpotentLieBCHGroup

variable {s d r : ℕ} {G : Geometry s d} {D : Scene} {p q : ℝ}

/-- The character coordinates refer to actual periods of rational central
lines. They need not be primitive periods. -/
def Mode (G : Geometry s d) (v : Fin r → G.L) (k : Fin r → ℤ) (T : Nil G) : Prop :=
  ∀ i (t : ℝ) y,
    T.observable (realBCHLine
      (hnil := G.model.filtration.realification.lowerCentralSeries_eq_bot)
      (Central.direction G.model (v i)) t • y) =
        character (k i • (t : Angle)) * T.observable y

def modeCost (p : ℝ) : ℝ :=
  let b := p^2 + 3*p + 4
  p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4

theorem modeCost_ge (hp : 0 ≤ p) : p ≤ modeCost p := by
  unfold modeCost
  exact ((le_add_of_nonneg_right zero_le_one).trans
    (le_add_of_nonneg_right (by positivity))).trans
      (le_add_of_nonneg_right (by positivity))

theorem modeCost_bound :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → modeCost p ≤ (p+C)^C := by
  let b : Polynomial ℕ := Polynomial.X ^ 2 + 3 * Polynomial.X + 4
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (Polynomial.X + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4)
  exact ⟨C,hC,fun p hp => by simpa [modeCost,b,Polynomial.eval₂_pow] using h p hp⟩

theorem many_mono (h : D.Many (exp p) (NativeTest G D.h p)) (hpq : p ≤ q) :
    D.Many (exp q) (NativeTest G D.h q) := by
  refine (h.mono (exp_le_exp.mpr hpq)).map ?_
  rintro u f _ ⟨T,hT⟩
  exact ⟨T,hT.mono hpq⟩

/-- Every retained block uses the original geometry. All blocks use one
frequency, and the cutoff and periodic multiplier on each are untouched. -/
theorem many_modes (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many (exp p) (NativeTest G D.h p)) (hp : 1 ≤ p)
    (hG : G.model.GeometryComplexityLE p)
    (hr : r ≤ d) (v : Fin r → G.L) (hz : ∀ i (w : G.L), ⁅v i,w⁆ = 0)
    (hv : ∀ i a, rationalLogHeight (G.model.basis.repr (v i) a) ≤ p)
    (hq : modeCost p ≤ q) :
    ∃ k : Fin r → ℤ, (∀ i, |(k i:ℝ)| ≤ exp q) ∧ D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v k t) := by
  classical
  let := G.model.metricSpace
  let A i := Central.action G.model (v i) (hz i)
  let b := p^2 + 3*p + 4
  let B : ℝ≥0 := ⟨exp (p^2 + 3*p), exp_nonneg _⟩
  have hp₀ := zero_le_one.trans hp
  have hpb : p+3 ≤ b := by dsimp [b]; nlinarith [sq_nonneg p]
  have hb : 0 ≤ b := by linarith
  have hr' : (Fintype.card (Fin r):ℝ) ≤ b := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hr).trans (hG.1.trans (by linarith))
  have hδ : (1/(2*exp p)/2)⁻¹ ≤ exp b := by
    rw [inv_div, div_div_eq_mul_div, div_one]
    refine le_trans ?_ (exp_le_exp.mpr hpb)
    rw [exp_add, show 2 * (2 * exp p) = exp p * 4 by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 3]) (exp_nonneg _)
  have hB : (B:ℝ) ≤ exp b := exp_le_exp.mpr (by dsimp [b]; linarith)
  obtain ⟨J,inst,ν,V,hcard,hheight,_,hops⟩ := exists_uniform_controlled_commuting_circle_operators
    A (fun i j => Central.commutes G.model (v i) (hz i) (v j) (hz j)) B
      (fun i => Central.displacement G.model (v i) (hz i) hG (hv i))
    _ b (by positivity) hb hr' hB hδ
  have hpq := (modeCost_ge hp₀).trans hq
  have hcost : p + 1 + 2*b*(2*b+2)^4 + (2*b+2)^4 ≤ q := hq
  have hbig : 2 * exp p * exp (2*b*(2*b+2)^4) ≤ exp q := by
    refine le_trans ?_ (exp_le_exp.mpr
      ((le_add_of_nonneg_right (by positivity : 0 ≤ (2*b+2)^4)).trans hcost))
    rw [exp_add,exp_add,mul_comm (2:ℝ) (exp p)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 1]) (exp_nonneg _)) (exp_nonneg _)
  suffices h' : ∃ j, D.Many (exp q)
      (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ Mode G v (ν j) t) by
    obtain ⟨j,hj⟩ := h'
    refine ⟨ν j,fun i => (hheight j i).trans (exp_le_exp.mpr ?_),hj⟩
    exact (le_add_of_nonneg_left (by positivity)).trans hcost
  apply many_component hd hy h (exp_le_exp.mpr hpq) hpq (exp_pos _) hcard hbig
    (fun j => Mode G v (ν j))
  intro t ht ht₁
  have hlip : (t.lipBound:ℝ) ≤ exp b := by
    refine le_trans ?_ (exp_le_exp.mpr (show p ≤ b by linarith))
    exact (le_add_of_nonneg_left (by positivity)).trans
      (RationalFilteredNilmanifold.Niltest.observable_budget ht)
  obtain ⟨hU,hchar,_,herr⟩ := hops t.observable t.lipBound t.normBound t.lipschitz t.norm_le hlip
  let U (j : J) : Nil G := {t with
    observable := V j t.observable
    lipschitz := (hU j).1
    norm_le := (hU j).2}
  refine ⟨U, fun j => ⟨ht.mono hpq,ht₁,?_⟩,fun x => herr (QuotientGroup.mk
    (G.model.filtration.realification.polynomialOrbitEval _ x t.orbit))⟩
  intro i a y
  have h₁ := hchar j i (a : Angle) y
  unfold A at h₁
  rw [Central.action_coe] at h₁
  exact h₁

end Chowla.Vertical

