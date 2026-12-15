module

public import Chowla.Direct.NativeSource

/-! # Inverse witnesses with a finite number of frozen observables -/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real

namespace Chowla.Direct

attribute [local instance] Roster.fin

variable {s : ℕ} {p q : ℝ}

/-- Uniform approximation on all integers, before the input or its
length has been chosen. The complexity stays independent of the mesh. -/
theorem Roster.exists_frozen (B : Roster s q) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ S : B.Selection,
      ∀ u, B.Realizes u → ∃ w ∈ (B.source S).tests, ∀ n, ‖u n - w n‖ ≤ ε :=
  ModelFamily.exists_selection B.families hε hε1

/-- A single list and a single set of observables suffice for all
positive interval lengths. The factor of two is paid only once. -/
theorem Roster.exists_frozen_inverse (B : Roster s q) (hp : 0 ≤ p)
    (hB : ∀ u, NativeWord s p u → B.Realizes u) (δ : ℝ)
    (hinv : ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p)) (NativeWord s p)) :
    ∃ A : Wave.Source, NativeSource s q A ∧
      ∀ M : ℕ, 0 < M → Sieve.InverseOn (s+1) M δ (exp (-p) / 2) (fun u => u ∈ A.tests) := by
  have he : exp (-p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hp)
  obtain ⟨S,hS⟩ := ModelFamily.exists_selection B.families
    (show 0 < exp (-p) / 2 by positivity) (by linarith)
  refine ⟨B.source S,⟨B,S,rfl⟩,fun M hM => ?_⟩
  rw [show exp (-p) / 2 = exp (-p) - exp (-p) / 2 by ring]
  apply hS.inverseOn (s+1) M hM
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv M hM f hf hG
  exact ⟨u,hB u hu,hc⟩

theorem NativeSource.bounds_of_cycle {A : Wave.Source}
    (hA : NativeSource s q A) (hs : 1 ≤ s) (hq : 0 ≤ q) {c : ℕ}
    (hcycle : ∀ r : ℝ, 0 ≤ r → ∀ u, NativeWord s r u → CyclicWitness s c r u) :
    SourceBounds s A := by
  obtain ⟨B,S,rfl⟩ := hA
  refine ModelFamily.source_bounds (c := c) (T := B.families) hs S
    (fun _ a => Geometry.word_codes a) q ?_
  intro r hr i a x
  exact hcycle r (hq.trans hr) _ ((Geometry.native_word a x).mono hr)

end Chowla.Direct
