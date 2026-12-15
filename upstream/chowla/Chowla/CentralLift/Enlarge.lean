module

public import Chowla.CentralLift.Packing
public import Mathlib.Data.Finset.Powerset

/-! # Greedy clusters and their enlargements -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι) {C : ℝ} {t : ℕ}

variable [Fintype α]

def candidates (C : ℝ) (t : ℕ) : Finset (Finset (Pt α)) :=
  F.pool.powerset.filter fun S => F.Cluster C S ∧ t ≤ S.card

lemma mem_candidates {S : Finset (Pt α)} :
    S ∈ F.candidates C t ↔ F.Cluster C S ∧ t ≤ S.card := by
  refine ⟨fun h => (mem_filter.mp h).2, fun h => ?_⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun z hz => F.pos.mem_pool.mpr (h.1.1 z hz)), h⟩

variable [DecidableEq α]

def enlarge (C : ℝ) (t : ℕ) (R : Finset (Pt α)) : Finset (Pt α) :=
  ((F.candidates C t).filter fun S => Meets F.occupancy S R).biUnion id

lemma mem_enlarge {R : Finset (Pt α)} {z : Pt α} :
    z ∈ F.enlarge C t R ↔ ∃ S ∈ F.candidates C t, Meets F.occupancy S R ∧ z ∈ S := by
  simp only [enlarge, mem_biUnion, mem_filter, id, and_assoc]

lemma subset_enlarge {R : Finset (Pt α)} (ht : F.occupancy < t)
    (hR : R ∈ F.candidates C t) : R ⊆ F.enlarge C t R := by
  obtain ⟨hc,hm⟩ := F.mem_candidates.mp hR
  exact fun _ h => F.mem_enlarge.mpr ⟨R, hR, (by simpa [Meets] using ht.trans_le hm), h⟩

/-- Every large candidate meeting a seed strongly can be adjoined at once. -/
theorem enlarge_cluster {R : Finset (Pt α)} (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : F.occupancy < t) (hR : R ∈ F.candidates C t) :
    F.Cluster (F.outer C) (F.enlarge C t R) := by
  obtain ⟨hr, hm⟩ := F.mem_candidates.mp hR
  have h₁ := F.small_mono (F.le_grow (F.grow_nonneg hC)) hs
  have h₀ := F.small_mono (F.le_grow hC) h₁
  constructor
  · intro z hz
    obtain ⟨S, hS, -, hz⟩ := F.mem_enlarge.mp hz
    exact (F.mem_candidates.mp hS).1.1 z hz
  · intro x hx y hy
    obtain ⟨S, hS, hSR, hx⟩ := F.mem_enlarge.mp hx
    obtain ⟨T, hT, hTR, hy⟩ := F.mem_enlarge.mp hy
    have hcS := (F.mem_candidates.mp hS).1
    have hcT := (F.mem_candidates.mp hT).1
    exact F.common h₁ (hcS.1 _ hx) (hcT.1 _ hy) (ht.trans_le hm)
      hr.1 (fun _ ha => F.between h₀ hcS hr hSR hx ha)
      (fun _ hb => F.between h₀ hcT hr hTR hy hb)

/-- A packing together with its domination property. -/
structure Seeds (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) : Prop where
  sub : G ⊆ F.candidates C t
  pair : Packed F.occupancy G
  dominates : ∀ S ∈ F.candidates C t, ∃ T ∈ G, Meets F.occupancy S T ∧ S.card ≤ T.card

lemma exists_seeds (ht : F.occupancy < t) : ∃ G, F.Seeds C t G := by
  have he : ∀ S ∈ F.candidates C t, Meets F.occupancy S S := by
    intro S hS
    obtain ⟨hc, hm⟩ := F.mem_candidates.mp hS
    exact (by simpa [Meets] using ht.trans_le hm)
  obtain ⟨G, hG, hp, hd⟩ := greedy F.occupancy _ he
  exact ⟨G, hG, hp, hd⟩

end Chowla.CentralLift.System
