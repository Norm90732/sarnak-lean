module

public import Chowla.CentralLift.Advance
public import Chowla.Lift.Starts

/-! # Initial clusters from two-step walks grouped by horizontal sum -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}

/-- A pair of directed comparisons from the middle point gives a colour
of the path between its endpoints. -/
def Colored (ab : Pt α × Pt α) (z : Pt α) (c : Hor ι) : Prop :=
  ∃ f g D B, F.Comp F.base z ab.1 f D ∧ F.Comp F.base z ab.2 g B ∧ g - f = c

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
lemma color_exists (he : F.Respects E) (hs : F.base ≤ F.limit)
    (z : Pt α) (ab : Pt α × Pt α) (hz : ab ∈ pairs F.pos E z) :
    ∃ c ∈ F.palette F.base ab.1 ab.2, F.Colored ab z c := by
  obtain ⟨ha,hb,-⟩ := mem_offDiag.mp hz
  obtain ⟨hpa,ha⟩ := (mem_adjacent F.pos).mp ha
  obtain ⟨hpb,hb⟩ := (mem_adjacent F.pos).mp hb
  obtain ⟨f,D,hf⟩ := he.2 ha
  obtain ⟨g,B,hg⟩ := he.2 hb
  have hbr := F.two hs hpa hpb (he.1 ha).1 (F.reverse hf) (F.reverse hg)
  have hid : -f - -g = g - f := by funext i; simp only [Pi.sub_apply,Pi.neg_apply];ring
  rw [hid] at hbr
  exact ⟨_,F.colors hs hbr,f,g,D,B,hf,hg,rfl⟩

theorem color_cluster (he : F.Respects E) (hs : F.base ≤ F.limit)
    (Z : Finset (Pt α)) (ab : Pt α × Pt α) (c : Hor ι) :
    F.Cluster F.initial (Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c) := by
  let S := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
  have rel (z) (hz : z ∈ S) := mem_offDiag.mp (mem_filter.mp hz).2.1
  have hlabel (z) (hz : z ∈ S) : z.2 ∈ F.P :=
    (he.1 ((mem_adjacent F.pos).mp (rel _ hz).1).2).1
  refine ⟨hlabel,?_⟩
  intro u hu v hv
  obtain ⟨ua,ub,hne⟩ := rel u hu
  have hdiff : ab.1.2 ≠ ab.2.2 := fun h => hne (adj_unique F.pos he.1 ua ub h)
  have ha := ((mem_adjacent F.pos).mp ua).1
  have hb := ((mem_adjacent F.pos).mp ub).1
  obtain ⟨f,g,A,B,hf,hg,hid⟩ := (mem_filter.mp hu).2.2
  obtain ⟨f',g',D,L,hf',hg',hid'⟩ := (mem_filter.mp hv).2.2
  have heq : f-f' = g-g' := by
    funext i
    have h := congrFun (hid.trans hid'.symm) i
    simp only [Pi.sub_apply] at h ⊢
    linarith only [h]
  have h1 := F.two hs (hlabel _ hu) (hlabel _ hv) ha hf hf'
  have h2 := F.two hs (hlabel _ hu) (hlabel _ hv) hb hg hg'
  rw [heq] at h1
  exact F.descend hs ha hb hdiff h1 h2

theorem rare_pairs (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ)
    (Z : Finset (Pt α))
    (hz : ∀ z ∈ Z, ¬ F.reached z.2 F.initial (σ*F.N) z.1) :
    ∑ z ∈ Z, ((pairs F.pos E z).card : ℝ) ≤ 2 * F.J₀ * σ * Y * F.N^3 := by
  have hN : 0 ≤ F.N := Nat.cast_nonneg _
  have bound (ab : Pt α × Pt α) :
      ((Z.filter fun z => ab ∈ pairs F.pos E z).card : ℝ) ≤ F.J₀ * (σ*F.N) := by
    let R (c : Hor ι) := Z.filter fun z => ab ∈ pairs F.pos E z ∧ F.Colored ab z c
    let T := F.palette F.base ab.1 ab.2
    have hsub : (Z.filter fun z => ab ∈ pairs F.pos E z) ⊆ T.biUnion R := by
      intro z h
      obtain ⟨hz',hab⟩ := mem_filter.mp h
      obtain ⟨c,hc,hcol⟩ := F.color_exists he hs z ab hab
      exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨hz',hab,hcol⟩⟩
    apply (Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)).trans
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ T, σ*F.N := by
        refine sum_le_sum fun c hc => ?_
        by_contra! h
        obtain ⟨z,hz'⟩ := card_pos.mp (Nat.cast_pos.mp ((mul_nonneg hσ hN).trans_lt h))
        exact hz z (mem_filter.mp hz').1 ⟨_,F.color_cluster he hs Z ab c,hz',h.le⟩
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (F.initial_cap _ _)) (by positivity)
  rw [sum_card_incidence Z (pairPool F.pos) (pairs F.pos E)
    (fun z _ => pairs_subset F.pos he.1 z)]
  calc
    _ ≤ ∑ _ ∈ pairPool F.pos, F.J₀ * (σ*F.N) := sum_le_sum fun ab _ => bound ab
    _ = ((pairPool F.pos).card : ℝ) * (F.J₀ * (σ * F.N)) := by simp
    _ ≤ (2 * Y * F.N^2) * (F.J₀ * (σ * F.N)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (Nat.cast_le.mpr (pairPool_bound F.pos)).trans
      rw [Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right hY (sq_nonneg _)
    _ = _ := by ring

end Chowla.CentralLift.System
