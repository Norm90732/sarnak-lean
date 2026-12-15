module

public import Chowla.CentralLift.Enlarge

/-! # Keeping track of overlap counts

A local packing bound controls the total cost of weak intersections.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι)
variable {C : ℝ} {t : ℕ} {G : Finset (Finset (Pt α))}

/-- Seeds whose enlargements meet a given enlargement. -/
def touching (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) (S : Finset (Pt α)) :=
  G.filter fun T => (F.enlarge C t S ∩ F.enlarge C t T).Nonempty

def packConst (C : ℝ) := 4 * F.occupancy * width (2 * F.outer C)

def cost (C : ℝ) (t : ℕ) (G : Finset (Finset (Pt α))) :=
  ∑ S ∈ G, (F.touching C t G S).card * F.occupancy

lemma pack_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) {S : Finset (Pt α)} (hS : S ∈ G) :
    (F.touching C t G S).card*t ≤ 2*(width (2*F.outer C) * F.P.card) := by
  let H := F.touching C t G S
  have hHG : H ⊆ G := filter_subset _ _
  have hd : Packed F.occupancy H :=
    fun _ hu _ hv he => hG.pair (hHG hu) (hHG hv) he
  have hcard := (F.mem_candidates.mp (hG.sub hS)).2
  have ht' : 0 < t := (Nat.zero_le _).trans_lt ht
  obtain ⟨a, ha⟩ := card_pos.mp (ht'.trans_le hcard)
  let W := F.window (2*F.outer C) (F.loc a)
  have hsub (T) (hT : T ∈ H) : T ⊆ W := by
    obtain ⟨hTG, z, hz⟩ := mem_filter.mp hT
    obtain ⟨hzS,hzT⟩ := mem_inter.mp hz
    have h₁ := F.enlarge_cluster hC hs ht (hG.sub hS)
    have h₂ := F.enlarge_cluster hC hs ht (hG.sub hTG)
    have ha' := F.subset_enlarge ht (hG.sub hS) ha
    intro v hv
    have hv' := F.subset_enlarge ht (hG.sub hTG) hv
    refine F.pos.mem_window.mpr ⟨h₂.1 _ hv', ?_⟩
    apply (abs_sub_le _ (F.loc z) _).trans
    apply (add_le_add (F.D_loc (h₂.2 _ hv' _ hzT)) (F.D_loc (h₁.2 _ hzS _ ha'))).trans
    exact le_of_eq (by ring)
  have hbound : W.card ≤ width (2*F.outer C) * F.P.card := F.pos.card_window _ _
  have hw : 4 * F.occupancy * W.card ≤ t^2 := by
    apply (Nat.mul_le_mul_left _ hbound).trans
    rw [← Nat.mul_assoc]
    exact hwin
  apply (local_pack W ht' hw hd hsub
    (fun T hT => (F.mem_candidates.mp (hG.sub (hHG hT))).2)).trans
  apply Nat.mul_le_mul_left
  apply le_trans _ hbound
  apply card_le_card
  intro v hv
  obtain ⟨T,hT,hv⟩ := mem_biUnion.mp hv
  exact hsub T hT hv

lemma cost_local (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (ht : F.occupancy < t)
    (hwin : F.packConst C * F.P.card ≤ t^2)
    (hG : F.Seeds C t G) :
    2 * F.cost C t G * t ≤ G.card * (F.packConst C * F.P.card) := by
  unfold cost
  rw [mul_sum, sum_mul, ← sum_const_nat (s := G)
    (f := fun _ => F.packConst C * F.P.card) (fun _ _ => rfl)]
  refine sum_le_sum fun S hS => ?_
  calc
    _ = 2 * F.occupancy * ((F.touching C t G S).card*t) := by ring
    _ ≤ _ := by
      apply (Nat.mul_le_mul_left _ (F.pack_local hC hs ht hwin hG hS)).trans
      exact le_of_eq (by unfold packConst; ring)

end Chowla.CentralLift.System
