module

public import Chowla.Paper.Plain
public import Chowla.Paper.Pigeonhole.Exit
public import Chowla.Minimax.Comparison

/-! # The local criterion before instantiating the inverse and lifting theorems

Only the auxiliary transfer for the prime mark is needed. The estimate on
unweighted Liouville windows enters through the iterated Gowers limit.
-/

@[expose] public section
set_option autoImplicit false

namespace Chowla
open Minimax Direct Wave Real Filter

theorem LocalUniformity.shift_of_native (h : LocalUniformity)
    (hc : ComparisonBound)
    (hsrc : ∀ s : ℕ, 1 ≤ s → ∀ δ : ℝ, 0 < δ →
      ∃ (A : Source) (κ : ℝ), 0 < κ ∧
        (∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ κ (fun u => u ∈ A.tests)) ∧
        SourceBounds s A ∧ ∃ q : ℝ, 0 ≤ q ∧ NativeSource s q A)
    (hi : ∀ s : ℕ, 1 ≤ s → ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p → ∀ M : ℕ, 0 < M →
      Sieve.InverseOn (s+1) M (exp (-p)) (exp (-((p+C)^C))) (NativeWord s ((p+C)^C))) :
    ShiftChowla := by
  have hI : InverseFamily NativeWord := ⟨fun _ _ _ h => h.bound, hi⟩
  refine Wave.shifted Prefix.ordinary_recovery ?_
  intro j hj δ hδ
  obtain _|s := j
  · omega
  have hs : 1 ≤ s := by omega
  obtain ⟨A,κ,hκ,hinv,hA,q,hq,hN⟩ := hsrc s hs δ hδ
  obtain ⟨hsmall,_⟩ := lifts_of_native_source hN (comparisons hc s q hq)
  have haux := small_approx hs hA hI hsmall
  have hdec := Paper.Pigeonhole.marked (h.plain_decay hs hA) hA.gram haux
  exact ⟨κ,A,hκ,(eventually_gt_atTop 0).mono hinv,hdec⟩

end Chowla
