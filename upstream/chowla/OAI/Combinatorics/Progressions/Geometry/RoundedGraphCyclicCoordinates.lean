/-
Derived from OpenAI, math/lean at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache-2.0. Adapted for Lean 4.35 and the module system.
-/
module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace OAI

section

namespace Erdos3.FreimanModel

def roundedGraphModuli {I : Type*} (N M : ℕ) : Option I → ℕ
  | none => N
  | some _ => M

def roundedGraphCoordinateEquiv {I : Type*} (N M : ℕ) :
    (ZMod N × (I → ZMod M)) ≃+ (∀ i : Option I, ZMod (roundedGraphModuli N M i)) where
  toFun x i := match i with
    | none => x.1
    | some j => x.2 j
  invFun x := (x none, fun i => x (some i))
  left_inv x := rfl
  right_inv x := by funext i; cases i <;> rfl
  map_add' x y := by funext i; cases i <;> rfl

theorem roundedGraphModuli_neZero {I : Type*} (N M : ℕ) [NeZero N] [NeZero M] :
    ∀ i : Option I, NeZero (roundedGraphModuli N M i) := by
  intro i
  cases i <;> dsimp [roundedGraphModuli] <;> infer_instance

end Erdos3.FreimanModel

end

end OAI
