module

public import Chowla.Entropy.Incidence

/-! # Prime bins and slots -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

/-- One prime bin. Finer bounds on the width will be imposed separately. -/
structure Bin where
  x : ℝ
  S : Finset ℕ
  hx : 1 ≤ x
  hm : 2 ≤ S.card
  hp : ∀ p ∈ S, Nat.Prime p
  lo : ∀ p ∈ S, x ≤ p
  hi : ∀ p ∈ S, (p : ℝ) ≤ 2*x
  small : ∑ p ∈ S, (p : ℝ)⁻¹ ≤ 1/2

namespace Bin

variable (b : Bin)
abbrev Letter := ↥b.S
def m : ℕ := b.S.card
def q : ℕ := Erase.modulus b.S
def cap : ℝ := 8*b.x / b.m
def mass : ℝ := b.m / b.x
end Bin

/-- A finite family of pairwise disjoint bins. -/
structure Slot where
  count : ℕ
  pos : 0 < count
  bin : Fin count → Bin
  disj : ∀ i j, i ≠ j → Disjoint (bin i).S (bin j).S

namespace Slot
variable (s : Slot)
abbrev Label := Fin s.count
def V : ℝ := ∑ i, (s.bin i).mass
def prior (i : s.Label) : ℝ := (s.bin i).mass / s.V
def S : Finset ℕ := univ.biUnion (fun i => (s.bin i).S)
def q : ℕ := ∏ i, (s.bin i).q
end Slot

end Chowla.Entropy
