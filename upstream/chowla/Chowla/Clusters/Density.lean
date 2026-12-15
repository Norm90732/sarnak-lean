module

public import Chowla.Clusters.Enlarge

/-! # Keeping track of overlap counts

The packing estimate is applied once to all ordered pairs and once
to the points in a single window. Multiplying the two estimates gives
the fourth power of the size threshold.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

lemma cross_card (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    ∀ S ∈ G, t^2 ≤ 2 * (cross S).card := by
  intro S hS
  obtain ⟨hc, hm⟩ := F.mem_candidates.mp (hG.sub hS)
  exact (Nat.pow_le_pow_left hm _).trans ((F.thin_cluster hc).cross_lower (ht.trans hm))

lemma pack_total (ht : 2 * width C ≤ t) (hG : F.Seeds C t G) :
    G.card*t^2 ≤ 2*(width C * F.P.card * F.pool.card) := by
  apply (packing_bound G t hG.pair (F.cross_card ht hG)).trans
  apply Nat.mul_le_mul_left
  have hxy (z : Pt α × Pt α) (hz : z ∈ G.biUnion cross) :
      z.1 ∈ F.pool ∧ z.2 ∈ F.window C (F.loc z.1) := by
    obtain ⟨S, hS, hz⟩ := mem_biUnion.mp hz
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
    have hc := (F.mem_candidates.mp (hG.sub hS)).1
    exact ⟨F.mem_pool.mpr (hc.1 _ hu), F.mem_window.mpr ⟨hc.1 _ hv, (hc.2 _ hv _ hu).1⟩⟩
  apply card_le_mul_card_image_of_maps_to (f := Prod.fst) (fun z hz => (hxy z hz).1)
  intro u hu
  apply le_trans _ (F.card_window C (F.loc u))
  refine card_le_card_of_injOn Prod.snd ?_ ?_
  · intro z hz
    obtain ⟨hz, he⟩ := mem_filter.mp hz
    exact he ▸ (hxy z hz).2
  · intro z hz w hw he
    exact Prod.ext ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm) he

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t^2 ≤ 2*(width (2*F.outer C) * F.P.card)^2 := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : (H : Set (Finset (Pt α))).PairwiseDisjoint cross :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  apply (packing_bound H t hd (fun T hT => F.cross_card ht hG T (hHG hT))).trans
  apply Nat.mul_le_mul_left
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  obtain ⟨a, ha⟩ := card_pos.mp ((width_pos C).trans_le (by omega : width C ≤ S.card))
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (h₂.2 _ hv' _ hzT).1 (h₁.2 _ hzS _ ha').1).trans
    exact le_of_eq (by ring)
  calc
    _ ≤ (W ×ˢ W).card := by
      apply card_le_card
      intro z hz
      obtain ⟨T, hT, hz⟩ := mem_biUnion.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hz).1
      exact mem_product.mpr ⟨hsub _ hT hu, hsub _ hT hv⟩
    _ ≤ _ := by
      rw [card_product, ← sq]
      exact Nat.pow_le_pow_left (F.card_window _ _) 2

/-- Total cost of all weak intersections of touching enlargements. -/
def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * width (F.outer C)

def packConst (C : ℝ) : ℕ :=
  4 * width C * (width (2 * F.outer C))^2 * width (F.outer C)

theorem cost_le (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : 2 * width C ≤ t)
    (hG : F.Seeds C t G) :
    F.cost C t G * t^4 ≤ F.packConst C * Fintype.card α * F.P.card^4 := by
  let M := 2 * (width (2 * F.outer C) * F.P.card)^2 * width (F.outer C)
  have hlocal : F.cost C t G * t^2 ≤ G.card * M := by
    unfold cost
    rw [sum_mul, ← sum_const_nat (s := G) (f := fun _ => M) (fun _ _ => rfl)]
    refine sum_le_sum fun S hS => ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ (F.pack_local hC hs ht hG hS)
  calc
    _ = F.cost C t G * t^2 * t^2 := by ring
    _ ≤ G.card * M * t^2 := Nat.mul_le_mul_right _ hlocal
    _ = G.card * t^2 * M := by ring
    _ ≤ 2*(width C * F.P.card * F.pool.card) * M :=
      Nat.mul_le_mul_right _ (F.pack_total ht hG)
    _ = _ := by rw [card_pool]; unfold M packConst; ring

end Chowla.Clusters.Frame
