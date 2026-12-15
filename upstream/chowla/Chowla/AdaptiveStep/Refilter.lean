module

public import Chowla.AdaptiveStep.Reduction
import OAI.Combinatorics.Progressions.Nilpotent.SimultaneousNiltestFactorization
import OAI.Combinatorics.Progressions.Estimates.AdaptedDiagramNativeExternalNet

/-! # Refiltration of one biased vertical test -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3

namespace Chowla.AdaptiveStep

universe u

theorem refilter (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Refiltration.{u} s C :=
  refilter_of_inputs
    (exists_lattice_normalized_niltest_factorization (s+1) (Nat.succ_pos s))
    RationalFilteredNilmanifold.exists_controlled_refiltration_model

end Chowla.AdaptiveStep
