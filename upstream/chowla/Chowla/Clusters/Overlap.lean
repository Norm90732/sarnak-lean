module

public import Chowla.Clusters.Density

/-! # Regular points and the total size of the seeds -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Points shared with a touching set but without two common labels. -/
def overlap (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α)))
    (J : Finset (Pt α) → Finset (Pt α)) (S : Finset (Pt α)) :=
  ((F.touching C t G S).filter fun T => ¬Strong (J S) (J T)).biUnion
    (fun T => J S ∩ J T)

lemma mem_overlap {S T : Finset (Pt α)} {z : Pt α}
    {J : Finset (Pt α) → Finset (Pt α)}
    (ht : T ∈ G) (hs : z ∈ F.enlarge C t S) (ht' : z ∈ F.enlarge C t T)
    (hw : ¬Strong (J S) (J T)) (hz : z ∈ J S) (hz' : z ∈ J T) :
    z ∈ F.overlap C t G J S :=
  mem_biUnion.mpr ⟨T, mem_filter.mpr ⟨mem_filter.mpr
    ⟨ht, ⟨z, mem_inter.mpr ⟨hs, ht'⟩⟩⟩, hw⟩, mem_inter.mpr ⟨hz, hz'⟩⟩

lemma overlap_le {J : Finset (Pt α) → Finset (Pt α)}
    (hthin : ∀ S ∈ G, Thin (J S) (width (F.outer C))) :
    (∑ S ∈ G, (F.overlap C t G J S).card) ≤ F.cost C t G := by
  refine sum_le_sum fun S hS => ?_
  unfold overlap
  apply (card_biUnion_le_card_mul _ _ (width (F.outer C))
    (fun T hT => (hthin S hS).card_le_of_weak (mem_filter.mp hT).2)).trans
  exact Nat.mul_le_mul_right _ (card_filter_le _ _)

/-- Count every point of the seeds once, plus the weak intersections. -/
theorem seed_size (hC : 0 ≤ C) (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    (∑ S ∈ G, S.card) ≤ F.pool.card + F.cost C t G := by
  let O := F.overlap C t G id
  let J (S : Finset (Pt α)) := S \ O S
  have hj : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
    intro S hS T hT hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hz
    have h₃ := (mem_sdiff.mp hz').1
    exact h₂ (F.mem_overlap (J := id) hT (F.subset_enlarge ht (hG.sub hS) h₁)
      (F.subset_enlarge ht (hG.sub hT) h₃) (fun h => h (hG.pair hS hT hne)) h₁ h₃)
  have hu : G.biUnion J ⊆ F.pool := by
    intro z hz
    obtain ⟨S,hS,hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((F.mem_candidates.mp (hG.sub hS)).1.1 z (mem_sdiff.mp hz).1)
  have ho : (∑ S ∈ G, (O S).card) ≤ F.cost C t G := by
    apply F.overlap_le
    intro S hS p
    exact ((F.thin_cluster (F.mem_candidates.mp (hG.sub hS)).1) p).trans
      (width_mono (F.le_outer hC))
  calc
    _ ≤ ∑ S ∈ G, ((J S).card + (O S).card) := by
      refine sum_le_sum fun S _ => ?_
      have hsub : S ⊆ J S ∪ O S := by
        intro z hz
        by_cases h : z ∈ O S
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩)
      exact (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← card_biUnion hj]
      exact add_le_add (card_le_card hu) ho

/-- All large candidates through z are mutually compatible. -/
def Regular (C : ℝ) (t : ℕ) (z : Pt α) : Prop :=
  ∀ S T : Finset (Pt α), F.Cluster C S → t ≤ S.card → z ∈ S →
    F.Cluster C T → t ≤ T.card → z ∈ T →
    ∀ u ∈ S, ∀ v ∈ T, F.D (F.grow (F.outer C)) u v

theorem regular_except (hC : 0 ≤ C) (hs : F.Small (F.outer C))
    (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∃ bad ⊆ F.pool, bad.card ≤ F.cost C t G ∧ ∀ z ∉ bad, F.Regular C t z := by
  let E := F.enlarge C t
  let O := F.overlap C t G E
  have hE (S) (hS : S ∈ G) : F.Cluster (F.outer C) (E S) :=
    F.enlarge_cluster hC hs ht (hG.sub hS)
  refine ⟨G.biUnion O, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨T, _, hz⟩ := mem_biUnion.mp hz
    exact F.mem_pool.mpr ((hE S hS).1 _ (mem_inter.mp hz).1)
  · exact card_biUnion_le.trans (F.overlap_le (fun S hS => F.thin_cluster (hE S hS)))
  · intro z hz S T hS hsm hzs hT htm hzt u hu v hv
    have hs' := F.mem_candidates.mpr ⟨hS, hsm⟩
    have ht' := F.mem_candidates.mpr ⟨hT, htm⟩
    obtain ⟨A,ha,hsa,-⟩ := hG.dominates S hs'
    obtain ⟨B,hb,htb,-⟩ := hG.dominates T ht'
    have hA : S ⊆ E A := fun _ hx => F.mem_enlarge.mpr ⟨S, hs', hsa, hx⟩
    have hB : T ⊆ E B := fun _ hx => F.mem_enlarge.mpr ⟨T, ht', htb, hx⟩
    have hstr : Strong (E A) (E B) := by
      by_contra hn
      exact hz (mem_biUnion.mpr ⟨A,ha,
        F.mem_overlap hb (hA hzs) (hB hzt) hn (hA hzs) (hB hzt)⟩)
    exact F.between hs (hC.trans (F.le_outer hC)) (hE _ ha) (hE _ hb)
      hstr (hA hu) (hB hv)

end Chowla.Clusters.Frame
