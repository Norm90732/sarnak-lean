module

public import Chowla.Terminal.Partition
public import Chowla.Direct.Geometry
public import Mathlib.Algebra.Ring.Periodic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Polynomial orbit tests with a periodic multiplier -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


open OAI.Erdos3 Real Direct
open scoped TensorProduct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {h u : ℕ} {p p' : ℝ} {f : Word}

abbrev Nil (G : Geometry s d) := G.model.Niltest (fun _ : Unit => 1)

/-- A bounded periodic multiple of an orbit, restricted to a
subinterval of the block. The complexity parameter is logarithmic. -/
structure Native (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word)
    (T : Nil G) : Prop where
  complexity : T.ComplexityLE p
  norm : T.normBound ≤ 1
  data : ∃ l r m : ℕ, u ≤ l ∧ l ≤ r ∧ r ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp p ∧
    ∃ ψ : Word, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l r then ψ n * T.eval (fun _ => n) else 0

def NativeTest (G : Geometry s d) (h : ℕ) (p : ℝ) (u : ℕ) (f : Word) : Prop :=
  ∃ T : Nil G, Native G h p u f T

variable {T : Nil G}

theorem Native.mono (hf : Native G h p u f T) (hp : p ≤ p') :
    Native G h p' u f T := by
  obtain ⟨l,r,m,hl,hr,ht,hm,hb,hw⟩ := hf.data
  exact ⟨hf.complexity.mono hp,hf.norm,l,r,m,hl,hr,ht,hm,hb.trans (exp_le_exp.mpr hp),hw⟩

