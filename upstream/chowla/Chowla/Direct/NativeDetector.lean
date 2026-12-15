module

public import Chowla.Direct.Builder
public import Chowla.Direct.Niltest

/-! # Cyclic and interval detectors for a frozen source -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

/-- Uniform cyclic detection for every native word of the given degree. -/
theorem exists_cyclic_native (s : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ p : ℝ, 0 ≤ p → ∀ u, NativeWord s p u → CyclicWitness s c p u := by
  obtain ⟨c,hc,hdet⟩ := exists_cyclicNiltestDetection.{0} s
  refine ⟨c,hc,?_⟩
  intro p hp u hu
  obtain ⟨_,D,T,hT,rfl⟩ := hu.fin
  exact hdet D.model (p + 8) (by linarith) (fun _ => 1) (fun _ => by decide)
    T (hT.mono (by linarith))

theorem NativeSource.bounds {s : ℕ} {q : ℝ} {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) : SourceBounds s A := by
  obtain ⟨c,_,hcycle⟩ := exists_cyclic_native s
  exact hA.bounds_of_cycle hs hq hcycle

end Chowla.Direct
