module

public import Chowla.CentralLift.Overlap

/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N²/t².
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hG : F.Seeds C t G) :
    ∃ K, F.Covers C t K ∧
      (∑ T ∈ K, T.card) ≤ 2 * F.pool.card + F.cost C t G := by
  let E := F.enlarge C t
  have chooseSeed (z : Pt α) : ∃ T : Finset (Pt α),
      ∀ S ∈ G, z ∈ E S → T ∈ G ∧ z ∈ E T ∧ S.card ≤ T.card := by
    let L := G.filter fun S => z ∈ E S
    by_cases h : L.Nonempty
    · obtain ⟨T,hT,hmax⟩ := L.exists_max_image card h
      exact ⟨T, fun S hS hz => ⟨(mem_filter.mp hT).1, (mem_filter.mp hT).2,
        hmax S (mem_filter.mpr ⟨hS,hz⟩)⟩⟩
    · exact ⟨∅, fun S hS hz => (h ⟨S,mem_filter.mpr ⟨hS,hz⟩⟩).elim⟩
  let A (z : Pt α) := Classical.choose (chooseSeed z)
  let J (S : Finset (Pt α)) := F.pool.filter fun z => A z = S ∧ z ∈ E S
  let L (S : Finset (Pt α)) := S ∪ J S
  have hj : (∑ S ∈ G, (J S).card) ≤ F.pool.card := by
    have hd : (G : Set (Finset (Pt α))).PairwiseDisjoint J := by
      intro S _ T _ hne
      exact disjoint_left.mpr fun _ hz hz' =>
        hne ((mem_filter.mp hz).2.1.symm.trans (mem_filter.mp hz').2.1)
    rw [← card_biUnion hd]
    apply card_le_card
    intro z hz
    obtain ⟨_, _, hz'⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp hz').1
  refine ⟨G.image L, ⟨?_, ?_⟩, ?_⟩
  · intro T hT
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hT
    apply F.cluster_mono (F.enlarge_cluster hC hs ht (hG.sub hS))
    exact union_subset (F.subset_enlarge ht (hG.sub hS)) (fun _ hz => (mem_filter.mp hz).2.2)
  · intro S hS hm z hz
    have hc := F.mem_candidates.mpr ⟨hS, hm⟩
    obtain ⟨T,hT,hst,hsize⟩ := hG.dominates S hc
    have hzT := F.mem_enlarge.mpr ⟨S,hc,hst,hz⟩
    obtain ⟨ha,hza,hle⟩ := Classical.choose_spec (chooseSeed z) T hT hzT
    have hj' : z ∈ J (A z) :=
      mem_filter.mpr ⟨F.pos.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size ht hG; omega

/-- Sum the local estimates and absorb the weak intersection cost. -/
theorem cost_bounds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    F.cost C t G ≤ F.pool.card ∧
    F.cost C t G * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  have hloc := F.cost_local hC hs ht hwin hG
  have h₁ : 2 * F.cost C t G ≤ G.card*t := by
    apply le_of_mul_le_mul_right _ ((Nat.zero_le _).trans_lt ht)
    rw [mul_assoc G.card, ← sq]
    exact hloc.trans (Nat.mul_le_mul_left _ hwin)
  have h₂ : G.card*t ≤ F.pool.card + F.cost C t G := by
    apply le_trans _ (F.seed_size ht hG)
    rw [← sum_const_nat (s := G) (f := fun _ => t) (fun _ _ => rfl)]
    exact sum_le_sum fun S hS => (F.mem_candidates.mp (hG.sub hS)).2
  have h₃ : G.card*t ≤ 2 * F.pool.card := by omega
  refine ⟨by omega,?_⟩
  apply le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ = 2 * F.cost C t G * t * t := by ring
    _ ≤ G.card * (F.packConst C * F.P.card) * t := Nat.mul_le_mul_right _ hloc
    _ = G.card*t * (F.packConst C * F.P.card) := by ring
    _ ≤ 2 * F.pool.card * (F.packConst C * F.P.card) := Nat.mul_le_mul_right _ h₃
    _ = _ := by rw [pool,F.pos.card_pool]; unfold P; ring

/-- Covering and regularity with explicit constants. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      bad.card * t^2 ≤ F.packConst C * Fintype.card α * F.P.card^2 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  obtain ⟨hc,he⟩ := F.cost_bounds hC hs ht hwin hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  rw [pool,F.pos.card_pool] at hc hsize
  rw [mul_assoc, P]
  omega

/-- Union of the candidates through a marked point. -/
def through (C : ℝ) (t : ℕ) (z : Pt α) :=
  ((F.candidates C t).filter fun S => z ∈ S).biUnion id

lemma subset_through {S : Finset (Pt α)} {z : Pt α}
    (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    S ⊆ F.through C t z :=
  fun _ h => mem_biUnion.mpr ⟨S,mem_filter.mpr ⟨F.mem_candidates.mpr ⟨hc,hm⟩,hz⟩,h⟩

theorem through_cluster {z : Pt α} (hr : F.Regular C t z) :
    F.Cluster (F.grow (F.outer C)) (F.through C t z) := by
  constructor
  · intro u hu
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    exact (F.mem_candidates.mp (mem_filter.mp hS).1).1.1 _ hu
  · intro u hu v hv
    obtain ⟨S,hS,hu⟩ := mem_biUnion.mp hu
    obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
    obtain ⟨hS,hzs⟩ := mem_filter.mp hS
    obtain ⟨hT,hzt⟩ := mem_filter.mp hT
    obtain ⟨hc,hm⟩ := F.mem_candidates.mp hS
    obtain ⟨hc',hm'⟩ := F.mem_candidates.mp hT
    exact hr S T hc hm hzs hc' hm' hzt u hu v hv

end Chowla.CentralLift.System
