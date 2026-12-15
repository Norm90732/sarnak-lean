module

public import Chowla.Direct.Net
public import Chowla.Sieve.Selection

/-! # Freezing observables before choosing the witness class

The retained observable on each model can be tested along every orbit.
The approximation in the inverse theorem is paid just once, at the
choice of the family. The entropy estimates for this family can later
be used at arbitrarily fine meshes.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3 Real
open scoped Classical

namespace Chowla.Direct

/-- A model of polynomial orbits with a variable observable. -/
structure ModelFamily where
  Observable : Type
  Param : Type
  word : Observable → Param → ℤ → ℂ
  bounded : ∀ a x t, ‖word a x t‖ ≤ 1
  affine : ∀ a x (u : ℤ) (p : ℕ), 0 < p →
    ∃ y, ∀ n, word a y n = word a x (u + p * n)
  freeze : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ D : Finset Observable, ∀ a, ∃ b ∈ D, ∀ x n, ‖word a x n - word b x n‖ ≤ ε

namespace ModelFamily

def fixed (T : ModelFamily) (a : T.Observable) : Family where
  Param := T.Param
  word := T.word a
  bounded := T.bounded a
  affine := T.affine a

variable {ι : Type*} (T : ι → ModelFamily)

/-- Availability of one of the original tests, before freezing. -/
def Represents (u : ℤ → ℂ) : Prop :=
  ∃ i, ∃ a : (T i).Observable, ∃ x : (T i).Param, (T i).word a x = u

abbrev Selection := ∀ i, Finset (T i).Observable

def picked (D : Selection T) (i : Σ i, ↥(D i)) : Family :=
  (T i.1).fixed i.2.val

def source (D : Selection T) : Wave.Source := Family.source (picked T D)

def Covers (D : Selection T) (ε : ℝ) : Prop :=
  ∀ u, Represents T u → ∃ w ∈ (source T D).tests, ∀ n, ‖u n - w n‖ ≤ ε

theorem exists_selection {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ D : Selection T, Covers T D ε := by
  choose D hD using fun i => (T i).freeze ε hε hε1
  refine ⟨D, ?_⟩
  rintro _ ⟨i,a,x,rfl⟩
  obtain ⟨b,hb,he⟩ := hD i a
  exact ⟨_, Family.mem_source (picked T D) ⟨i,⟨b,hb⟩⟩ x, he x⟩

variable {T} {D : Selection T}

/-- No additional cost in the correlation other than the original
uniform approximation. -/
theorem Covers.inverseOn {ε δ κ : ℝ} (h : Covers T D ε) (s M : ℕ) (hM : 0 < M)
    (hinv : Sieve.InverseOn s M δ κ (Represents T)) :
    Sieve.InverseOn s M δ (κ - ε) (fun w => w ∈ (source T D).tests) := by
  intro f hf hG
  obtain ⟨u,hu,hc⟩ := hinv f hf hG
  obtain ⟨w,hw,hclose⟩ := h u hu
  refine ⟨w,hw,?_⟩
  have hQ : (Finset.Ico 0 (M : ℤ)).Nonempty := ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have herr := norm_finiteCorrelation_sub_le hQ f u w hf (fun n _ => hclose n)
  have hsub := (norm_sub_norm_le _ _).trans herr
  linarith

theorem source_codes [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    LogCodes (Family.value (picked T D)) :=
  Family.logCodes _ (fun i => hc i.1 i.2.val)

theorem source_net [Fintype ι] (D : Selection T)
    (hc : ∀ i, ∀ a : (T i).Observable, LogCodes ((T i).word a)) :
    Gram.PolyNet (source T D).system :=
  (source_codes D hc).polyNet rfl

theorem source_direct {d c : ℕ} {p : ℝ} (D : Selection T) (hd : 1 ≤ d) (hp : 0 ≤ p)
    (h : ∀ i, ∀ a : (T i).Observable, ∀ x, CyclicWitness d c p ((T i).word a x)) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ M : ℕ, 0 < M → Extract.Direct (source T D).integer (d + 1) M
      (exp (-p)) (exp (-((p + C) ^ C))) := by
  obtain ⟨C,hC,hdet⟩ := exists_source_direct d hd c
  refine ⟨C,hC,hdet p hp _ ?_⟩
  rintro _ ⟨_ | ⟨⟨i,a⟩,x⟩,rfl⟩
  · intro N _ f _ hcor
    exfalso
    apply (exp_pos (-(p + 8))).not_ge
    simpa [Family.value, finiteCorrelation] using hcor
  · exact h i a.val x

end ModelFamily
end Chowla.Direct
