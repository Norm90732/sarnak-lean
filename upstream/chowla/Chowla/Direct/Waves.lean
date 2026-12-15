module

public import Chowla.Direct.Transfer
public import Chowla.Direct.Rows
public import Chowla.Waves.System
public import Chowla.Extract.Atoms

/-! # The direct estimate for integer waves and local rows -/

@[expose] public section
set_option autoImplicit false
open Finset OAI.Erdos3
open Chowla.Reverse Chowla.Extract
open scoped BigOperators Classical

namespace Chowla.Direct

/-- Any order-connected cut has a half-open representation on a given
finite window, including the case of empty intersection. -/
theorem cut_on_window (M : ℕ) (I : Set ℤ) (hI : I.OrdConnected) :
    ∃ a b : ℕ, a ≤ b ∧ b ≤ M ∧ ∀ x ∈ window M,
      x ∈ I ↔ x ∈ Ico (a : ℤ) (b : ℤ) := by
  let S := (window M).filter fun x => x ∈ I
  by_cases hs : S.Nonempty
  · have hmin := mem_filter.mp (S.min'_mem hs)
    have hmax := mem_filter.mp (S.max'_mem hs)
    have hm := mem_Ico.mp hmin.1
    have hn := mem_Ico.mp hmax.1
    have hlo := S.min'_le _ (S.max'_mem hs)
    refine ⟨(S.min' hs).toNat, (S.max' hs).toNat + 1, by omega, by omega, ?_⟩
    intro x hx
    rw [mem_Ico]
    constructor
    · intro hi
      have h : x ∈ S := mem_filter.mpr ⟨hx, hi⟩
      have := S.min'_le _ h
      have := S.le_max' _ h
      omega
    · intro h
      exact hI.out hmin.2 hmax.2 (Set.mem_Icc.mpr (by omega))
  · refine ⟨0, 0, le_rfl, Nat.zero_le _, ?_⟩
    intro x hx
    have hn : x ∉ I := fun hi => hs ⟨x, mem_filter.mpr ⟨hx, hi⟩⟩
    simp [hn]

/-- Every phased interval piece inherits the direct estimate from the
uncut cyclic tests. -/
theorem exists_source_direct (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      ∀ A : Wave.Source, (∀ u ∈ A.tests, CyclicWitness d c p u) →
      ∀ M : ℕ, 0 < M → Extract.Direct A.integer (d + 1) M
        (Real.exp (-p)) (Real.exp (-((p + C) ^ C))) := by
  obtain ⟨C, hC, hdet⟩ := exists_cut_transfer d hd c
  refine ⟨C, hC, ?_⟩
  intro p hp A hA M hM F U hF hU hc
  let : NeZero M := ⟨hM.ne'⟩
  obtain ⟨u,hu,z,hz,I,hI,he⟩ := hU
  obtain ⟨a,b,hab,hb,hmem⟩ := cut_on_window M I hI
  let V (x : ℤ) := u x * finiteIndicator (Ico (a : ℤ) (b : ℤ)) x
  have heq : finiteCorrelation (window M) F U = star z * finiteCorrelation (window M) F V := by
    rw [finiteCorrelation, finiteCorrelation, mul_expect]
    apply expect_congr rfl
    intro x hx
    rw [he, hmem x hx]
    unfold V finiteIndicator
    by_cases h : x ∈ Ico (a : ℤ) (b : ℤ)
    · rw [ite_eq_left h, ite_eq_left h, mul_one, star_mul]
      ring
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, star_zero, mul_zero, mul_zero]
  rw [heq, norm_mul, norm_star, hz, one_mul] at hc
  exact hdet p hp u (hA u hu) M a b hab hb F hF hc

/-- The same local input to the short-grid method also yields long
row powers directly in the regime N = P M. -/
theorem rows_of_hasRows {W : Raise.IntegerWaves} {s M P N : ℕ} {T : Finset ℕ}
    {B : ℤ → ℂ} {C : ℕ → ℤ → ℂ} {δ τ : ℝ}
    (hC : HasRows W N T C)
    (hs : 0 < s) (hP : 0 < P) (hM : 0 < M) (hN : N = P * M)
    (hT : T.Nonempty) (hj : ∀ j ∈ T, P ≤ j ∧ j < 2 * P)
    (hB : Supported N B) (hBu : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 ≤ δ) (hτ : 0 < τ)
    (hd : Extract.Direct W s M δ τ)
    (hc : 4 * δ ≤ ‖finiteCorrelation (window N) B (fun x => 𝔼 j ∈ T, C j x)‖) :
    τ ^ (2 ^ s) * δ ≤ rows s M T B := by
  have hj' (j) (h : j ∈ T) : 0 < j ∧ N ≤ j * M ∧ j * M ≤ 2 * N := by
    obtain ⟨hlo, hhi⟩ := hj j h
    rw [hN, ← mul_assoc]
    exact ⟨hP.trans_le hlo, Nat.mul_le_mul_right M hlo, Nat.mul_le_mul_right M hhi.le⟩
  refine rows_of_detects hB (hN.symm ▸ Nat.mul_pos hP hM) hT hj' hτ.le ?_ hc
  intro j h b _
  have he (U : ℤ → ℂ) : Extract.slice j 1 b U = fun y => U ((b : ℤ) + j * y) := by
    funext y
    simp [Extract.slice]
  simpa only [he] using
    hC.detect hB hBu hs hM hδ hτ hd h (hj' j h).1 (j := 1) Nat.zero_lt_one (b : ℤ)

end Chowla.Direct
