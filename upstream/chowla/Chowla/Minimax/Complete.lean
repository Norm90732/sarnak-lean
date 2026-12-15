module

public import Chowla.Minimax.Comparison
public import Chowla.LocalLift.Theorem

/-! # Product comparisons at every order and precision

The geometric comparison applies with the number of witness tracks
determined by the precision of separation. Only the dimension of the
original source factor enters the kernel bound. The same statement
therefore applies both to a fixed auxiliary accuracy and to the varying
accuracy of the walk.
-/

@[expose] public section
set_option autoImplicit false
namespace Chowla.Minimax

theorem all_comparisons (s : ℕ) (q : ℝ) (hq : 0 ≤ q) : Comparisons s q :=
  comparisons LocalLift.comparison s q hq

end Chowla.Minimax
