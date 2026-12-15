module

public import Chowla.Direct.NativeSource
public import Chowla.Direct.Operations
public import Chowla.Direct.Product

/-! # Native tests for interval pieces of a source -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open OAI.Erdos3
open scoped Classical

namespace Chowla.Direct.NativeSource

variable {s : ℕ} {q p : ℝ} {A : Wave.Source}

theorem native (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.tests) : NativeWord s p u := by
  rcases hA.mem hu with rfl | h
  · exact NativeWord.const s hp (z := 0) (by simp)
  · exact h.mono hqp

theorem piece (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℤ → ℂ} (hu : u ∈ A.integer.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℤ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,z,hz,I,hI,h⟩ := hu
  exact ⟨_,(hA.native hp hqp hw).phase hz.le,I,hI,h⟩

theorem atom (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ I : Set ℕ, I.OrdConnected ∧
      ∀ x, u x = if x ∈ I then v x else 0 := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  have hm : Monotone (fun x : ℕ => (x:ℤ)) := fun _ _ he => Int.ofNat_le.mpr he
  refine ⟨v,hv,_,hI.preimage_mono hm,fun x => ?_⟩
  simpa using h x

theorem atom_on_window (hA : NativeSource s q A) (hp : 4 ≤ p) (hqp : q ≤ p)
    {u : ℕ → ℂ} (hu : u ∈ A.system.atoms) (M : ℕ) :
    ∃ v : ℤ → ℂ, NativeWord s p v ∧ ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧
      ∀ x : ℕ, x < M → u x =
        v x * finiteIndicator (Finset.Ico (a:ℤ) (b:ℤ)) (x:ℤ) := by
  obtain ⟨w,hw,rfl⟩ := hu
  obtain ⟨v,hv,I,hI,h⟩ := hA.piece hp hqp hw
  obtain ⟨a,b,hab,hb,he⟩ := cut_on_window M I hI
  refine ⟨v,hv,a,b,hab,hb,fun x hx => ?_⟩
  change w (x:ℤ) = _
  rw [h,he (x:ℤ) (Finset.mem_Ico.mpr (by omega))]
  simp [finiteIndicator,mul_ite]

end Chowla.Direct.NativeSource
