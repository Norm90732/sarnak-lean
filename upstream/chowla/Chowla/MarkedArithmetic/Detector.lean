module

public import Chowla.MarkedArithmetic.Sliding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

def Allowed (d c M : ℕ) (p B : ℝ) (f : ℤ → ℂ) : Prop :=
  ∃ u : ℤ → ℂ, Direct.CyclicWitness d c p u ∧ (∀ x, ‖u x‖ ≤ 1) ∧
  ∃ q : ℕ, ∃ _h : NeZero q, ∃ w : ZMod q → ℂ,
    (∀ j, ‖w j‖ ≤ 1) ∧ (∑ j, ‖w j‖) ≤ Real.exp B ∧
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      f = fun x => u x * finiteIndicator (Ico (a:ℤ) (b:ℤ)) x * w (x:ZMod q)

lemma detector (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p B : ℝ, 0 ≤ p →
      ∀ D M : ℕ, ∀ [NeZero D] [NeZero M], 2*M ≤ D →
      ∀ A ε : ℝ, 1 ≤ A → 0 ≤ ε → ∀ k : ℕ,
      ∀ v f : ℤ → ℂ, Allowed d c M p B f →
      Detected d D M (2^(d+1)+k) (A * Real.exp (-p) + ε^(2^(d+1)))
        (ε^(2^(d+1)) * A^k) ((M:ℝ)/D*(A * Real.exp (-((p+C)^C+B))-2*ε)) v f := by
  obtain ⟨C,hC,hdet⟩ := Direct.exists_weighted_cyclic_transfer d hd c
  refine ⟨C,hC,?_⟩
  intro p B hp D M _ _ hMD A ε hA hε k v f hf
  obtain ⟨u,hu,hu',q,hq,w,hw,hw',a,b,hab,hb,rfl⟩ := hf
  refine ⟨?_,hdet p hp u hu hu' q w B hw hw' D M a b hMD hab hb v A ε k hA hε⟩
  intro x _
  rw [norm_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) (hw _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (finiteIndicator_norm_le_one _ x)).trans (hu' x))

end Chowla.MarkedArithmetic
