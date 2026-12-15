module

public import Chowla.Paper.Transfer
public import Chowla.Paper.Main
public import Chowla.LocalLift.Theorem
public import Chowla.Direct.Main

/-! # The local criterion for ordinary Chowla

In the forward direction a pigeonhole argument chooses the prime strips
at an arbitrarily large integer ratio. It uses an elementary dyadic prime
count. No prime number theorem or Riemann hypothesis is assumed.

The reverse implication follows by expanding finite cubes and
bounding those with repeated vertices.
-/

@[expose] public section
set_option autoImplicit false

namespace Chowla

theorem LocalUniformity.shiftChowla (h : LocalUniformity) :
    ShiftChowla :=
  h.shift_of_native LocalLift.comparison Direct.exists_source Direct.exists_native_inverse

theorem shiftChowla_iff_localUniformity :
    ShiftChowla ↔ LocalUniformity :=
  ⟨ShiftChowla.localUniformity,LocalUniformity.shiftChowla⟩

theorem localUniformity_iff_integerAffineChowla :
    LocalUniformity ↔ IntegerAffineChowla :=
  shiftChowla_iff_localUniformity.symm.trans shiftChowla_iff_integerAffineChowla

theorem localUniformity_iff_paperMain :
    LocalUniformity ↔ Paper.Main :=
  shiftChowla_iff_localUniformity.symm.trans shiftChowla_iff_paperMain

end Chowla
