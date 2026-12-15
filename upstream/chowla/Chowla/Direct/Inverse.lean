module

public import Chowla.Direct.Geometry
public import Chowla.Sieve.Selection
public import OAI.Combinatorics.Progressions.Lattices.NativeIntegerIntervalInverse

/-! # The native inverse theorem as a witness on a zero-based interval -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] NativeSampleCorrelation.lie NativeSampleCorrelation.algebra
  NativeSampleCorrelation.topology NativeSampleCorrelation.topologicalAdd
  NativeSampleCorrelation.continuousSMul NativeSampleCorrelation.hausdorff
  Geometry.lie Geometry.algebra Geometry.topology Geometry.topologicalAdd
  Geometry.continuousSMul Geometry.hausdorff

/-- The complexity budget for every detected test is the same as the
exponent in its correlation lower bound. -/
theorem exists_native_inverse (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s + 1) M (exp (-p)) (exp (-((p + C)^C)))
        (NativeWord s ((p + C)^C)) := by
  obtain ⟨C,hC,hinv⟩ := exists_native_integer_interval_inverse s hs
  refine ⟨C,hC,?_⟩
  intro p hp M hM f hf hG
  let : NeZero M := ⟨hM.ne'⟩
  have h := hinv 0 M hp f
  rw [zero_add] at h
  obtain ⟨V,hV⟩ := h hf hG.le
  let D : Geometry s V.dim := { L := V.L, model := V.model }
  exact ⟨fun x => V.test.eval (fun _ => x),
    ⟨V.dim,D,V.test,V.complexity,hV,rfl⟩, V.correlation⟩

end Chowla.Direct
