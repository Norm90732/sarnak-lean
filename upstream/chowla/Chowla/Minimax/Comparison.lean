module

public import Chowla.Minimax.Endpoint
public import Chowla.Direct.Comparison

/-! # Native local comparison gives the two uniform raising estimates -/

@[expose] public section
set_option autoImplicit false
namespace Chowla.Minimax
open Direct Wave

def ComparisonBound : Prop :=
  ∀ s k : ℕ, ∃ C : ℕ, 2 ≤ C ∧ LocalLift.Comparison s k C

theorem comparisons (h : ComparisonBound) (s : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    Comparisons s q := by
  intro k _
  obtain ⟨C,_,hc⟩ := h (max k s) ⌈q⌉₊
  exact ⟨C,bundle_comparison (s:=k) (s₀:=s) hc hq⟩

theorem native_estimates (h : ComparisonBound) {s : ℕ} {q : ℝ} {A : Source}
    (hs : 1 ≤ s) (hq : 0 ≤ q) (hA : SourceBounds s A) (hu : NativeSource s q A)
    (hi : InverseFamily NativeWord) :
    SmallApprox A.system ∧
      ∃ t : ℝ, 0 < t ∧ ∀ c : ℝ, 0 < c → c ≤ t → Raise.LargeApprox A.system c :=
  estimates_of_native_source hs hA hu hi (comparisons h s q hq)

end Chowla.Minimax
