module

public import Chowla.MarkedArithmetic.Detector
public import Chowla.MarkedArithmetic.Scales
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real
open scoped BigOperators

/-- All quantitative assumptions in one finite, readily checked predicate.
The truncation cap is exp(p/2); the higher moment index k may grow. -/
structure Feasible (d C i K M D n k : ℕ) (p B P U H N L : ℝ) : Prop where
  dimension : 2^(d+1)*i ≤ K
  length : 2*M ≤ D
  width : 0 ≤ L
  span : (M:ℝ) ≤ exp L
  sizes : Scales M D (2^(d+1)) k p ((p+C)^C+B)
  second : inputCost i n 2 U H N ≤ n*exp (p/16)
  high : inputCost i n (2^(d+1)+k) U H N ≤ n*exp (p*k/8)
  cube : powerCost (d+1) K n D P U H N L ≤ n*exp (-4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N : ℝ}

theorem Data.direct (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := detector d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L Hf a f hf
  let q := (p+C)^C+B
  have hp := Hf.sizes.p_pos
  have hA : 1 ≤ exp (p/2) := one_le_exp_iff.mpr (by positivity)
  have hc (j : ℕ) (hj : j ∈ range n) :=
    hdet p B hp.le D M Hf.length _ (exp (-q)) hA (exp_pos _).le k
      (v A (a+j)) (f j) (hf j hj)
  apply (h.sliding Hf.dimension Hf.width Hf.span
    (by positivity) (by positivity) Hf.sizes.rpos (exp_pos (-p/8)) a f hc).trans
  exact Hf.sizes.recombine (Nat.cast_nonneg n) Hf.second Hf.high Hf.cube

end Chowla.MarkedArithmetic
