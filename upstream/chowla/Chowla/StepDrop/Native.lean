module

public import Chowla.StepDrop.Assemble
public import Chowla.AdaptiveStep.Refilter
public import Chowla.Vertical.Native

/-! # A biased polynomial orbit factors through a rational subgroup

The middle polynomial has all logarithmic coefficients in a rational
Lie subalgebra of controlled height. No element of its realification
that is central in the ambient group can act on the observable with
a nontrivial scalar multiplier.

The proof descends the degree after freezing the two outer factors.
At each descent the new observable is a pullback identity on the whole
intermediate group. The return uses a filtered rational linear section
for both outer factors and solves the group identity for the middle.
Consequently the induction depth is independent of the dimension.
-/

@[expose] public section
set_option autoImplicit false

namespace Chowla.StepDrop

universe u

theorem criterion (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C :=
  criterion_of_inputs Chowla.Vertical.top_frequency Chowla.AdaptiveStep.refilter s

end Chowla.StepDrop
