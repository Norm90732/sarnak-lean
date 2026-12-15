module

public import Chowla.Paths.PrimeBudget
public import Chowla.Lift.Kernel
public import Chowla.PrimeTwist.Majorant

/-! # The four-step graph construction for labelled dyadic-prime edges

The ambient threshold is independent of the finite vertex set, the
placement of the vertices, the prescribed edge set and the choice of σ.
-/

@[expose] public section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {Y Q d A a : ℝ}

theorem density_kernel {α : Type*} [Fintype α] [DecidableEq α] (hY : 0 < Y)
    {P : Finset ℕ} (hp : 0 < P.card) {E : Edges α}
    (hd : 8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ) :
    8 * d * mass (1 / Y) (univ : Finset α) ≤
      edges (1 / Y) (kernel Y P E) univ univ := by
  rw [kernel_edges hY, mass, card_univ, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  field_simp

/-- Stable data on the induced labelled graph. -/
def Prepared {α : Type*} [Fintype α] [DecidableEq α] (Y : ℝ) (P : Finset ℕ)
    (E : Edges α) (d σ : ℝ) (U W : Finset α) (V : ℕ → Finset α) : Prop :=
  Stable (1 / Y) arithmeticConst (spectralError P.card)
    (side arithmeticConst d) (floorDeg arithmeticConst d σ)
    (width arithmeticConst d σ) (totalLoss P.card) σ (beta arithmeticConst d σ)
    (kernel Y P (induced E (V 4))) U W V

/-- Direct input from the prime expansion theorem to the uniform construction.
Here 8d is the input edge density. A common lower bound A dᵏ is
permitted for all test-set thresholds used in the applications. -/
theorem eventually_prepare_primes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 < A) (k : ℕ) (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {X : α → ℝ} {E : Edges α} {d σ : ℝ},
      Positions E X P Y Q → Balanced E → Range A k d σ →
      (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d σ U W V := by
  filter_upwards [eventually_dyadic_budget hGRH arithmeticConst_pos hA k ha,
    eventually_majorant hGRH, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
      with Y hb hmaj hy
  intro Q hQ hQY
  let P := dyadicPrimes Q
  obtain ⟨hN,_,hsteps,hadm⟩ := hb Q hQ hQY
  have hP : 0 < P.card := Nat.cast_pos.mp hN
  refine ⟨hP,hsteps,?_⟩
  intro α inst dec ne X E d σ hpos hsym hr hdens hcount
  have hY := hpos.ypos
  have hw : 0 < 1 / Y := by positivity
  have h₁ : Real.log Y ^ 44 ≤ Q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log Y) (show 44 ≤ 1000000 by decide)).trans hQ
  have h₂ : Q ≤ Y :=
    (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.hQ (show 1 ≤ 3 by decide)).trans hQY
  have hm : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E) := by
    apply hmaj Q h₁ h₂ X E _ hpos.sep hpos.labels
    · intro x y p q h
      exact (hpos.loc h).trans (by linarith [hpos.hQ])
    · intro x
      constructor <;> linarith [(hpos.scale x).1,(hpos.scale x).2]
  have hm0 : 0 < mass (1 / Y) (univ : Finset α) := by
    rw [mass, card_univ]
    exact mul_pos hw (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨U,W,hs⟩ := prepare (hpos.bounds hsym hP) hw hm hm0 hpos.mass_bound
    (density_kernel hY hP hcount) (hadm d σ hr hdens)
  refine ⟨U,W,layer (1 / Y) (kernel Y P E) (floorDeg arithmeticConst d σ) (U ∪ W),?_⟩
  rw [Prepared, kernel_induced]
  exact hs

end Chowla.Paths
