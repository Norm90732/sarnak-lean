module

public import Chowla.LocalLift.Positive
public import Chowla.StepDrop.Native

/-! # Simultaneous comparison of actual residue averages with global lifts

The base trajectory is fixed in the image of a filtered homomorphism.
The simultaneous exceptions are uniform over the admissible tests,
the residue-wise polynomial lifts and the upper bound on the global
average. The exponent depends only on the step and a bound for the
dimension of the kernel.
-/

@[expose] public section
set_option autoImplicit false

namespace Chowla.LocalLift

theorem comparison (s k : ℕ) : ∃ m, 2 ≤ m ∧ Comparison s k m :=
  comparison_of_criterion s k (StepDrop.criterion.{0} s)

end Chowla.LocalLift
