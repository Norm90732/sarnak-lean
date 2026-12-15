module

public import Chowla.LocalSieve.Bounds
public import Chowla.LocalSieve.BCH
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The zero-kernel estimate in the geometric parameter range -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct NNReal
namespace Chowla.LocalSieve

theorem bch_uniform_power (s : ℕ) :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      (e : Module.Basis ι ℚ L) (hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥)
      (Γ : Subgroup (NilpotentLieBCHGroup L s hnil)) (l Ht : ℕ) (u : ℝ)
      (hl : 0 < l) (_hin : scaledIntegerGrid l ⊆ bchSubgroupCoordinates e Γ)
      (hout : bchSubgroupCoordinates e Γ ⊆ denominatorGrid l),
      (∀ i j k, RationalHeightLE (lieStructureConstants e i j k) Ht) →
      0 ≤ u → (Fintype.card ι : ℝ) ≤ u → (Ht : ℝ) ≤ Real.exp u → (l : ℝ) ≤ Real.exp u →
      ∀ (P H₀ H Q : ℕ) (T : ℝ), H₀^2 ≤ P → H₀ ≤ H →
      1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp u → T ≤ Real.exp u →
      Real.log P ≤ (H₀:ℝ)^(1/5:ℝ) → Real.exp ((u+D)^D) ≤ H₀ →
      letI := realificationQuotientMetricSpace e Γ l hl hout
      let X := NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil) ⧸
        Γ.map NilpotentLieBCHGroup.realificationHom
      ∀ traj : ℕ → X, Uniform P (P*H) Q T dist traj := by
  obtain ⟨D,hD,h⟩ := bch_uniform s 3
  refine ⟨D+10,by omega,?_⟩
  intro ι L _ _ _ _ _ _ _ e hnil Γ l Ht u hl hin hout hc hu hd hHt hl'
    P H₀ H Q T hp hh hQ hT hq ht hlog hsize
  have hd' : 12 ≤ D+10 := by omega
  have hlower : (12 : ℝ) ≤ u + (D+10 : ℕ) :=
    (by exact_mod_cast hd' : (12:ℝ) ≤ (D+10 : ℕ)).trans (le_add_of_nonneg_left hu)
  have hbase : (200:ℝ)^4 ≤ H₀ := by
    calc
      _ ≤ 12^12 := by norm_num
      _ ≤ (u + (D+10 : ℕ))^12 := pow_le_pow_left₀ (by norm_num) hlower _
      _ ≤ (u + (D+10 : ℕ))^(D+10) :=
        pow_le_pow_right₀ (by linarith only [hlower]) hd'
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans ((Real.add_one_le_exp _).trans hsize)
  have hbase' : 200^4 ≤ H₀ := by exact_mod_cast hbase
  have hp' := (Nat.le_self_pow (by decide : 2 ≠ 0) H₀).trans hp
  have hT' := zero_le_one.trans hT
  exact h e hnil Γ l Ht u hl hin hout hc hu hd hHt hl' P H₀ H Q T
    (hbase'.trans hp') (by omega) hp' hh hQ hT (radius_bound hu hq ht hT')
    (room_of_power hu hD (by omega) hq ht hT' hlog hsize)

end Chowla.LocalSieve
