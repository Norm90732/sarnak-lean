module

public import Chowla.Transport.Exceptions
public import Chowla.Transport.Choices
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Finite transport down a subgroup chain

A pair of left and right factors (A,R) leaves A⁻¹gR⁻¹ as its
remainder. Factoring the remainder by (B,C) gives the pair
(AB,CR). Each stage fixes its list before seeing the prime, residue
or local factors. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law

variable {G : Type*} [Group G]

abbrev Action (G : Type*) [Group G] := ∀ p : ℕ, Fin p → G →* G
abbrev Bound (G : Type*) := G → G → Prop

def comp (z w : G × G) : G × G := (z.1 * w.1, w.2 * z.2)
def rem (g : G) (z : G × G) : G := z.1⁻¹ * g * z.2⁻¹

def residual (l : G →* G) (z : G × G) (a r : G) : G × G :=
  ((l z.1)⁻¹ * a, r * (l z.2)⁻¹)

/-- Intermediate form. The row condition and the global remainder
must both land in the next subgroup, with updated local bounds. -/
def Step (L : Action G) (B U V : Subgroup G) (loc loc' out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ V) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          let t := residual (L p b) z a r
          t.1 ∈ V ∧ t.2 ∈ V ∧ loc' t.1 t.2

/-- The global pair is selected from a fixed list. Only its position
in the list is allowed to depend on the local factorization. -/
def Factor (L : Action G) (B U : Subgroup G) (loc out : Bound G)
    (P T c m : ℕ) : Prop :=
  ∀ g ∈ U, ∃ E ⊆ primes P, T*E.card ≤ c*(primes P).card ∧
    ∃ S : Finset (G × G), S.card ≤ m ∧
      (∀ z ∈ S, out z.1 z.2 ∧ rem g z ∈ B) ∧
      ∀ p ∈ primes P, p ∉ E → ∀ b : Fin p, ∀ a ∈ U, ∀ r ∈ U, loc a r →
        rem (L p b g) (a,r) ∈ B → ∃ z ∈ S,
          a⁻¹ * L p b z.1 ∈ B ∧ r * (L p b z.2)⁻¹ ∈ B

variable {L : Action G} {B U V : Subgroup G} {loc loc' out out' finalBound : Bound G}
  {P T c c' m m' : ℕ}

theorem rem_comp (g : G) (z w : G × G) : rem g (comp z w) = rem (rem g z) w := by
  simp only [rem, comp, mul_inv_rev]
  group

theorem rem_residual (l : G →* G) (g : G) (z : G × G) (a r : G) :
    rem (l (rem g z)) (residual l z a r) = rem (l g) (a,r) := by
  simp only [rem, residual, map_mul, map_inv]
  group

theorem Factor.terminal (L : Action G) (B : Subgroup G) (loc : Bound G)
    (P T : ℕ) (h : out 1 1) : Factor L B B loc out P T 0 1 := by
  refine fun g hg => ⟨∅, empty_subset _, by simp, {(1,1)}, by simp, ?_, ?_⟩
  · simp [h, rem, hg]
  · intro p hp he b a ha r hr _ _
    exact ⟨(1,1), mem_singleton_self _, by simp [B.inv_mem ha], by simp [hr]⟩

theorem Step.compose (h : Step L B U V loc loc' out P T c m)
    (h' : Factor L B V loc' out' P T c' m')
    (hcomp : ∀ A R A' R' : G, out A R → out' A' R' → finalBound (A*A') (R'*R)) :
    Factor L B U loc finalBound P T (c+m*c') (m*m') := by
  classical
  intro g hg
  obtain ⟨E,hE,he,S,hs,hglobal,hlocal⟩ := h g hg
  choose! F hf hfc W hw hglob hloc using fun z hz => h' (rem g z) (hglobal z hz).2
  let E' := E ∪ S.biUnion F
  let S' := S.biUnion (fun z => (W z).image (comp z))
  refine ⟨E', ?_, ?_, S', ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact hE hp
    obtain ⟨z,hz,hp⟩ := mem_biUnion.mp hp
    exact hf z hz hp
  · calc
      _ ≤ T * (E.card + ∑ z ∈ S, (F z).card) := Nat.mul_le_mul_left _
        ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
      _ = T * E.card + ∑ z ∈ S, T*(F z).card := by rw [mul_add, mul_sum]
      _ ≤ c * (primes P).card + ∑ _z ∈ S, c' * (primes P).card :=
        add_le_add he (sum_le_sum hfc)
      _ = (c+S.card*c') * (primes P).card := by
        rw [sum_const, smul_eq_mul]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _)
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _z ∈ S, m' := sum_le_sum fun z hz => card_image_le.trans (hw z hz)
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hs
  · intro w hw
    obtain ⟨z,hz,hw⟩ := mem_biUnion.mp hw
    obtain ⟨z',hz',rfl⟩ := mem_image.mp hw
    rw [rem_comp]
    exact ⟨hcomp _ _ _ _ (hglobal z hz).1 (hglob z hz z' hz').1, (hglob z hz z' hz').2⟩
  intro p hp hgood b a ha r hr hl hrem
  have he' : p ∉ E := fun he => hgood (mem_union_left _ he)
  obtain ⟨z,hz,ha',hr',ht⟩ := hlocal p hp he' b a ha r hr hl hrem
  have hf' : p ∉ F z := fun he => hgood (mem_union_right _ (mem_biUnion.mpr ⟨z,hz,he⟩))
  obtain ⟨w,hw,hw₁,hw₂⟩ := hloc z hz p hp hf' b _ ha' _ hr' ht
    (by rw [rem_residual]; exact hrem)
  refine ⟨comp z w, mem_biUnion.mpr ⟨z,hz,mem_image_of_mem _ hw⟩, ?_, ?_⟩
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₁
  · simpa only [comp, residual, map_mul, mul_inv_rev, inv_inv, mul_assoc] using hw₂

end Chowla.Transport
