module

public import Chowla.Direct.Models
public import Chowla.Direct.Inverse
public import Chowla.Direct.NativeDetector
public import Chowla.Direct.Piece
public import Chowla.Direct.Degree

/-! # A simultaneous native witness and detector

The source below may be chosen once for the required inverse threshold.
Its witnesses, dictionaries and direct estimates then work at every
positive interval length.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real

namespace Chowla.Direct

theorem exists_source (s : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (A : Wave.Source) (κ : ℝ), 0 < κ ∧
      (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
      SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A :=
  source_of_native s hs δ hδ (exists_native_inverse s hs) (exists_roster s) (exists_cyclic_native s)

end Chowla.Direct
