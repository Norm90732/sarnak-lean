module

public import Chowla.Clusters.Overlap

/-! # Covering all sufficiently large clusters and regularity

The size threshold t may be taken to be the ceiling of η times the
number of prime labels. The covering and the exceptional set have
a common excess bounded by an explicit constant times |A|N⁴/t⁴.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Lift
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Each covered point has a covering cluster at least as large as any
candidate through that point. -/
def Covers (C : ℝ) (t : ℕ) (K : Finset (Finset (Pt α))) : Prop :=
  (∀ T ∈ K, F.Cluster (F.outer C) T) ∧
  ∀ S, F.Cluster C S → t ≤ S.card → ∀ z ∈ S, ∃ T ∈ K, z ∈ T ∧ S.card ≤ T.card

lemma cover_seeds (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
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
      mem_filter.mpr ⟨F.mem_pool.mpr (hS.1 z hz), rfl, hza⟩
    exact ⟨L (A z), mem_image_of_mem _ ha, mem_union_right _ hj',
      hsize.trans (hle.trans (card_le_card subset_union_left))⟩
  · calc
      _ ≤ ∑ S ∈ G, (L S).card := sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ S ∈ G, (S.card + (J S).card) := sum_le_sum (fun S _ => card_union_le _ _)
      _ ≤ _ := by rw [sum_add_distrib]; have := F.seed_size hC ht hG; omega

/-- Finite covering and regularity with the fourth power of t cleared. -/
theorem covering (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) * t^4 ≤ 2 * F.pool.card * t^4 +
        F.packConst C * Fintype.card α * F.P.card^4 ∧
      bad.card * t^4 ≤ F.packConst C * Fintype.card α * F.P.card^4 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  have he := F.cost_le hC hs ht hG
  refine ⟨K,bad,hK,hpool,hreg,?_,(Nat.mul_le_mul_right _ hbad).trans he⟩
  apply (Nat.mul_le_mul_right _ hsize).trans
  rw [add_mul]
  exact Nat.add_le_add_left he _

/-- A real relative threshold gives total size at most 3|A|N and at most
packConst(C)|A|/η⁴ exceptional points when packConst(C) ≤ η⁴N. -/
theorem covering_relative (hC : 0 ≤ C) (hs : F.Small (F.outer C)) {η : ℝ}
    (hη : 0 < η) (hN : 0 < F.P.card) (hm : (F.packConst C : ℝ) ≤ η^4 * F.P.card)
    (ht : 2 * width C ≤ t) (hcut : η * F.P.card ≤ (t : ℝ)) :
    ∃ K bad, F.Covers C t K ∧ bad ⊆ F.pool ∧ (∀ z ∉ bad, F.Regular C t z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ F.packConst C * (Fintype.card α : ℝ) / η^4 := by
  obtain ⟨G,hG⟩ := F.exists_seeds ht
  obtain ⟨K,hK,hsize⟩ := F.cover_seeds hC hs ht hG
  obtain ⟨bad,hpool,hbad,hreg⟩ := F.regular_except hC hs ht hG
  have hc := F.cost_le hC hs ht hG
  have hpow : η^4 * (F.P.card : ℝ)^4 ≤ (t : ℝ)^4 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hcut _
  have hcost : (F.cost C t G : ℝ) * η^4 ≤ F.packConst C * (Fintype.card α : ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (F.P.card : ℝ)^4)
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans
    exact_mod_cast hc
  have hpool' : F.cost C t G ≤ F.pool.card := by
    have hx : (F.cost C t G : ℝ) ≤ (F.pool.card : ℝ) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < η^4)
      rw [card_pool, Nat.cast_mul]
      apply hcost.trans
      apply (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _)).trans
      exact le_of_eq (by ring)
    exact_mod_cast hx
  refine ⟨K,bad,hK,hpool,hreg,?_,?_⟩
  · rw [card_pool] at hpool' hsize
    rw [mul_assoc]
    omega
  · apply (Nat.cast_le.mpr hbad).trans
    exact (le_div_iff₀ (by positivity : 0 < η^4)).mpr hcost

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

/-- At a regular point the root is good simultaneously for every incident
large cluster, regardless of the path by which it was reached. -/
theorem regular_root {z : Pt α} (hr : F.Regular C t z)
    (hs : F.Small (F.grow (F.outer C))) (ht : 2 * width C ≤ t)
    {S : Finset (Pt α)} (hc : F.Cluster C S) (hm : t ≤ S.card) (hz : z ∈ S) :
    ∃ β : ℝ, Near ((z.2 : ℝ)^F.d * β - F.φ z.1) 0 ∧
      ∀ T : Finset (Pt α), F.Cluster C T → t ≤ T.card → z ∈ T →
        ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * β - F.φ v.1)
          (F.grow (F.outer C) / (F.H * F.Q^F.d)) := by
  have h := F.subset_through hc hm hz
  obtain ⟨a,ha,-,b,hb,-,hne⟩ := strong_iff.mp (F.strong_self hc ht hm)
  have he := strong_iff.mpr ⟨a,h ha,h ha,b,h hb,h hb,hne⟩
  obtain ⟨β,hβ,hgood⟩ := F.root hs (F.through_cluster hr) (h hz) he
  exact ⟨β,hβ,fun T hT ht' hz' v hv => hgood v (F.subset_through hT ht' hz' hv)⟩

end Chowla.Clusters.Frame
