module

public import Chowla.Vertical.Fibre
public import Chowla.Minimax.Residues
import Mathlib.Tactic.Linarith

/-! # Freezing the arithmetic, interval and residue parameters -/

@[expose] public section
noncomputable section
open Finset Chowla.LocalSieve Chowla.Minimax
open scoped BigOperators
namespace Chowla.Vertical

variable {N J Q p q : ℕ} (b : Fin p) (hJ : 0 < J) (hq : 0 < q) (c : ℕ → Fin Q)

/-- Subdivide the local indices themselves into residue classes.
This also fixes the global residue and does not require that p be prime. -/
def cell (i : ℕ) : Fin Q × Fin J × Fin q :=
  (c (b.val + p*i), grid N hJ (b.val+p*i), ⟨i%q, Nat.mod_lt i hq⟩)

theorem cell_middle (hc : ∀ d, (c ⁻¹' {d}).OrdConnected) {i j m : ℕ}
    (hj : j < length N b) (he : cell (N:=N) b hJ hq c i = cell (N:=N) b hJ hq c j)
    (hi : i ≤ m) (hm : m ≤ j) (hr : m%q = i%q) :
    cell (N:=N) b hJ hq c m = cell (N:=N) b hJ hq c i := by
  have hn := lt_length.mp hj
  have h₁ := Nat.add_le_add_left (Nat.mul_le_mul_left p hi) b.val
  have h₂ := Nat.add_le_add_left (Nat.mul_le_mul_left p hm) b.val
  have ha : b.val+p*m < N := h₂.trans_lt hn
  have hb : b.val+p*i < N := h₁.trans_lt ha
  simp only [cell, Prod.mk.injEq] at he ⊢
  refine ⟨?_,Fin.ext ?_, Fin.ext hr⟩
  · exact (hc _).out (show b.val+p*i ∈ c ⁻¹' {c (b.val+p*i)} from rfl)
      (show b.val+p*j ∈ c ⁻¹' {c (b.val+p*i)} from he.1.symm) ⟨h₁,h₂⟩
  · have hh := congrArg Fin.val he.2.1
    rw [grid_val hJ hb, grid_val hJ hn] at hh
    rw [grid_val hJ ha, grid_val hJ hb]
    exact le_antisymm
      ((Nat.div_le_div_right (Nat.mul_le_mul_right _ h₂)).trans_eq hh.symm)
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ h₁))

theorem cell_progression (hc : ∀ d, (c ⁻¹' {d}).OrdConnected)
    (hp : 0 < length N b) (g : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ i < length N b, g i ≤ 2) (havg : δ ≤ 𝔼 i ∈ range (length N b), g i) :
    ∃ a M : ℕ, 0 < M ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧
      (∀ t < M, a+q*t < length N b ∧
        cell (N:=N) b hJ hq c (a+q*t) = cell (N:=N) b hJ hq c a) ∧
      δ/2 ≤ 𝔼 t ∈ range M, g (a+q*t) := by
  let e := cell (N:=N) b hJ hq c
  obtain ⟨k,hk,hu,hv⟩ := dense_fibre (nonempty_range_iff.mpr hp.ne') e g hδ
    (fun i hi => hg i (mem_range.mp hi)) havg
  let S := (range (length N b)).filter (fun i => e i = k)
  have hsame (i) (hi : i ∈ S) (j) (hj : j ∈ S) : e i = e j :=
    (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
  have hres (i) (hi : i ∈ S) (j) (hj : j ∈ S) : i%q = j%q :=
    congrArg (fun e : Fin Q × Fin J × Fin q => e.2.2.val) (hsame i hi j hj)
  have hmid (i) (hi : i ∈ S) (j) (hj : j ∈ S) (t) (h₁ : i ≤ t)
      (h₂ : t ≤ j) (h₃ : t%q = i%q) : t ∈ S := by
    have hj' := mem_range.mp (mem_filter.mp hj).1
    refine mem_filter.mpr ⟨mem_range.mpr (h₂.trans_lt hj'), ?_⟩
    exact (cell_middle b hJ hq c hc hj' (hsame i hi j hj) h₁ h₂ h₃).trans (mem_filter.mp hi).2
  obtain ⟨a,M,hM,he⟩ := progression_of_mid hk hq hres hmid
  have hs (t : ℕ) (ht : t < M) : a+q*t ∈ S :=
    by
      unfold S
      rw [he]
      exact mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  refine ⟨a,M,hM,?_,?_,?_⟩
  · rw [he, card_image_of_injective _ (ap_injective hq a)] at hu
    simp only [card_range, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at hu
    convert hu using 1
    ring
  · intro t ht
    have ha : a ∈ S := by simpa using hs 0 hM
    exact ⟨mem_range.mp (mem_filter.mp (hs t ht)).1, hsame _ (hs t ht) _ ha⟩
  · rwa [he, expect_image (ap_injective hq a).injOn] at hv

end Chowla.Vertical
