module

public import Chowla.Pair.Statement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open OAI.Erdos3 OAI.Erdos3.RationalFilteredNilmanifold
open Levels Direct StepDrop Terminal MarkedGraph Real
open scoped TensorProduct BigOperators ComplexConjugate

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} (G : Geometry s d)

/-- Project a lifted group element before reduction modulo the lattice. -/
def see (i : Bool) : (square G).RealGroup →* G.model.RealGroup :=
  NilpotentLieBCHGroup.realificationMap
    (hnil := (square G).filtration.lowerCentralSeries_eq_bot)
    (hM := G.model.filtration.lowerCentralSeries_eq_bot)
    (liePiEval (M := fun _ : Bool => G.L) i)

/-- Lift a central translation on just one coordinate. -/
def put (i : Bool) (z : G.model.RealGroup) : (square G).RealGroup :=
  ⟨(LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord⟩

theorem see_put (i : Bool) (z : G.model.RealGroup) : see G i (put G i z) = z := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = z.coord
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) i) = r ⊗ₜ[ℚ] x
    rw [Pi.single_eq_same]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem see_other {i j : Bool} (hij : j ≠ i) (z : G.model.RealGroup) :
    see G j (put G i z) = 1 := by
  apply NilpotentLieBCHGroup.ext
  change realificationLieHom (liePiEval (M := fun _ : Bool => G.L) j)
    ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ z.coord) = 0
  generalize z.coord = v
  induction v using TensorProduct.inductionOn with
  | tmul r x =>
    change r ⊗ₜ[ℚ] ((Pi.single i x : Bool → G.L) j) = 0
    rw [Pi.single_eq_of_ne hij,TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem coordinate_ext {g g' : (square G).RealGroup}
    (h : ∀ i, see G i g = see G i g') : g = g' := by
  have proj (v : ℝ ⊗[ℚ] (Bool → G.L)) (i : Bool) :
      TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L) v i =
        realificationLieHom (liePiEval (M := fun _ : Bool => G.L) i) v := by
    induction v using TensorProduct.inductionOn with
    | tmul r x => rfl
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  apply NilpotentLieBCHGroup.ext
  apply (TensorProduct.piRight ℚ ℝ ℝ (fun _ : Bool => G.L)).injective
  funext i
  rw [proj,proj]
  exact congrArg (fun x : G.model.RealGroup => x.coord) (h i)

theorem put_commute (i : Bool) (z : G.model.RealGroup) (hz : ∀ x, Commute z x)
    (x : (square G).RealGroup) : Commute (put G i z) x := by
  apply coordinate_ext G
  intro j
  rw [map_mul,map_mul]
  by_cases h : j = i
  · subst j
    rw [see_put]
    exact hz _
  · rw [see_other G h,one_mul,mul_one]

theorem put_mem (i : Bool) (K : LieSubalgebra ℚ (Bool → G.L))
    (hK : ∀ x : G.L, x ∈ LieAlgebra.center ℚ G.L → (Pi.single i x : Bool → G.L) ∈ K)
    (z : G.model.RealGroup)
    (hz : z.coord ∈ (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ) :
    (put G i z).coord ∈ realificationLieSubalgebra K := by
  have hm : (LieAlgebra.center ℚ G.L).toSubmodule.baseChange ℝ ≤
      (K.toSubmodule.baseChange ℝ).comap
        ((LinearMap.single ℚ (fun _ : Bool => G.L) i).baseChange ℝ) := by
    rw [Submodule.baseChange_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact Submodule.tmul_mem_baseChange_of_mem 1 (show Pi.single i x ∈ K.toSubmodule from hK x hx)
  exact hm hz

/-- The nontrivial vertical character at either endpoint rules out the
corresponding rational coordinate center in the comparison subgroup.
No relation is needed between the two characters. -/
theorem central_excludes {A D : Nil G} (hA : VerticalTest A) (hD : VerticalTest D)
    (K : LieSubalgebra ℚ (Bool → G.L))
    (view : Bool → (square G).Space → G.model.Space)
    (hview : ∀ i z x, view i (z • x) = see G i z • view i x)
    (F : (square G).Space → ℂ)
    (hF : ∀ x, F x = A.observable (view false x) * star (D.observable (view true x)))
    (hAvoid : ∀ z : (square G).RealGroup, z.coord ∈ realificationLieSubalgebra K →
      (∀ x, Commute z x) → ∀ c : ℂ, (∀ x, F (z • x) = c * F x) → c = 1) :
    Excludes K := by
  intro i hK
  cases i with
  | false =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hA
    apply hc
    apply hAvoid (put G false z) (put_mem G false K hK z hz) (put_commute G false z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : true ≠ false),one_smul,he,mul_assoc]
  | true =>
    obtain ⟨z,hz,hz',c,hc,he⟩ := hD
    have hc' : star c ≠ 1 := by
      intro h
      exact hc (by simpa using congrArg star h)
    apply hc'
    apply hAvoid (put G true z) (put_mem G true K hK z hz) (put_commute G true z hz')
    intro x
    rw [hF,hF,hview,hview,see_put,see_other G (by decide : false ≠ true),one_smul,he,star_mul]
    ring

end Chowla.Pair
