module

public import Chowla.Terminal.Reduction
public import Chowla.MarkedGraph.Selection
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Selection of many disjoint intervals with large correlation -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped Classical ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph


/-- Data held fixed through the descent in dimension. -/
structure Scene where
  x : ℝ
  P : ℕ
  Q : ℕ
  h : ℕ
  S : Finset ℕ
  j : ℕ

namespace Scene

variable (D : Scene)

def X := ⌈D.x⌉₊
def U := primes D.Q
def Y := MarkedGraph.height D.X D.h
def sizeAt (u : ℕ) (f : Word) := ‖score D.S D.U D.j D.h u f‖
def massAt (u : ℕ) := blockMass D.S D.U D.j D.h u

def Window (a b B C : ℝ) : Prop :=
  TerminalWindow D.x D.P D.Q D.h D.S a b B C

def MassError (ε : ℝ) : Prop :=
  (∑ u ∈ Ico D.X (2*D.X), |D.massAt u - D.h|) ≤ ε * D.X * D.h / 8

/-- A large individual block. Both thresholds are explicit. -/
structure Large (T : ℝ) (u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u D.h f
  bounded : UnitTest f
  mass : D.massAt u ≤ 2*D.h
  corr : (D.h:ℝ) ≤ T * D.sizeAt u f

/-- The same test model works on all retained blocks. The polynomial
and observable parameters may depend on the block. -/
structure Many (T : ℝ) (M : ℕ → Word → Prop) : Prop where
  one : 1 ≤ T
  data : ∃ V : Finset ℕ, Blocks D.X D.h (fun x : V => x.val) ∧
    D.Y ≤ T * V.card ∧ ∀ u ∈ V, ∃ f, M u f ∧ D.Large T u f


variable {D : Scene} {M M' : ℕ → Word → Prop} {T T' : ℝ} {V : Finset ℕ}
  {f : Word} {u : ℕ} {A : Family}

theorem size_nonneg (D : Scene) (u : ℕ) (f : Word) : 0 ≤ D.sizeAt u f := norm_nonneg _

theorem Large.mono (h : D.Large T u f) (ht : T ≤ T') : D.Large T' u f :=
  {h with corr := h.corr.trans (mul_le_mul_of_nonneg_right ht (size_nonneg ..))}

theorem Many.transfer (h : D.Many T M) (ht : T ≤ T')
    (hf : ∀ u f, D.Large T u f → M u f → ∃ g, M' u g ∧ D.Large T' u g) :
    D.Many T' M' := by
  obtain ⟨V,hV,hd,hg⟩ := h.data
  refine ⟨h.one.trans ht,V,hV,hd.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)),
    fun u hu => ?_⟩
  obtain ⟨f,hm,hl⟩ := hg u hu
  exact hf u f hl hm

theorem many_of_large (hh : 0 < D.h) (hr : 1 ≤ R D.x)
    (he : D.MassError (1/(R D.x)^2))
    (hf : ¬ LocalSum A D.S D.U D.j D.h D.X (1/(R D.x)^2)) :
    D.Many (4*(R D.x)^2) (Test A D.h) := by
  unfold LocalSum at hf
  push Not at hf
  obtain ⟨f,hf,hb⟩ := hf
  have hr' : 0 < R D.x := by linarith

  obtain ⟨V,hV,hd,hv,hg⟩ := select_blocks hh (by positivity)
    (fun u hu => (hf u hu).unit) hb.le he
  refine ⟨by nlinarith,V,hv,?_,fun u hu => ?_⟩
  · change (1/(R D.x)^2/4) * D.Y ≤ (V.card:ℝ) at hd
    field_simp at hd
    linarith
  · obtain ⟨h₁,h₂⟩ := hg u hu
    refine ⟨f u,hf u (hV hu),(hf u (hV hu)).support,(hf u (hV hu)).unit,h₂,?_⟩
    change 1/(R D.x)^2/4 * D.h ≤ D.sizeAt u (f u) at h₁
    field_simp at h₁
    linarith

