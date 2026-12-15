/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Basic

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3

theorem finite_cover_inside_image {X Y I : Type*} [Nonempty X] [PseudoMetricSpace Y]
    (f : X → Y) (c : I → Y) {δ : ℝ} (hcover : ∀ x, ∃ i, dist (f x) (c i) ≤ δ) :
    ∃ a : I → X, ∀ x, ∃ i, dist (f x) (f (a i)) ≤ 2 * δ := by
  classical
  let a : I → X := fun i => if h : ∃ x, dist (f x) (c i) ≤ δ then Classical.choose h
    else Classical.ofNonempty
  have ha (i : I) (h : ∃ x, dist (f x) (c i) ≤ δ) : dist (f (a i)) (c i) ≤ δ := by
    simpa only [a, dite_eq_left h] using Classical.choose_spec h
  refine ⟨a, ?_⟩
  intro x
  obtain ⟨i, hi⟩ := hcover x
  refine ⟨i, (dist_triangle (f x) (c i) (f (a i))).trans ?_⟩
  rw [dist_comm (c i)]
  linarith [ha i ⟨x, hi⟩]

end Erdos3

end

end OAI
