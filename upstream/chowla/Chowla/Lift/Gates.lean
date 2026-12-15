module

public import Chowla.Lift.Failures
public import Chowla.Clusters.Uniform

/-! # Simultaneous transport and regularity over all radii -/

@[expose] public section

namespace Chowla.Lift

open Finset Chowla.Clusters Chowla.Clusters.Frame
noncomputable section

variable {α : Type*} {F : Frame α} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

def baseRadius (F : Frame α) := F.grow (1/10)

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Frame α) (σ θ : ℝ) : Prop where
  ready : F.Ready (baseRadius F) σ θ
  packing : (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((9 : ℝ)/10)
  movement : 2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)

theorem Sized.lift (h : Sized F σ θ) (hr : r ∈ F.P) (ψ : α → ℝ) :
    Sized (F.lifted r hr ψ) σ θ := by
  refine ⟨h.ready.lift hr ψ,?_,?_⟩
  · change ((F.lifted r hr ψ).packConst ((F.lifted r hr ψ).radii (baseRadius F) 11) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.packing
  · change 2 * (moveConst ((F.lifted r hr ψ).outer
      ((F.lifted r hr ψ).radii (baseRadius F) 11)) : ℝ) ≤ _
    rw [lifted_radii]
    exact h.movement

theorem Sized.pack (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) ≤ F.N^((96 : ℝ)/100) :=
  h.packing.trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num))

theorem Sized.small (h : Sized F σ θ) : F.Small (1/10) := by
  have hc := h.ready.nonneg
  have hle : 1/10 ≤ F.radii (baseRadius F) 11 := h.ready.hC.trans (F.radii_ge hc 11)
  have h0 : 0 ≤ F.radii (baseRadius F) 11 := hc.trans (F.radii_ge hc 11)
  exact F.small_mono ((hle.trans (F.le_outer h0)).trans (F.le_grow (h0.trans (F.le_outer h0))))
    h.ready.hsmall

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii (baseRadius F) 11) : ℝ) * F.N^((4:ℝ)/100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N =
    F.N ^ ((-1:ℝ)/10000 + 1) by rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (moveConst (F.outer (F.radii (baseRadius F) 11)) : ℝ) * F.N^((105:ℝ)/100) ≤
      F.weak * F.N^2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Frame.weak
  rw [← Real.rpow_add hp, show F.N ^ ((-1:ℝ)/10000) * F.N^2 =
    F.N ^ ((-1:ℝ)/10000 + 2) by rw [Real.rpow_add hp,Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N^3 := by
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N^2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.ready.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold Frame.N; ring

theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii (baseRadius F) 11) F.threshold (x,r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  obtain ⟨_,bad,_,_,hr,_,hb⟩ := h.ready.cover h.pack (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x,r) ∈ bad
  refine ⟨B,fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _,hz⟩)),?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x,r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨K,_,hc,_,_,hk,_⟩ := h.ready.cover h.pack (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii (baseRadius F) i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r,?_,?_⟩
  · intro r E' hle V
    refine ⟨K,hc,?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq,hn,_⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii (baseRadius F) i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N^3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T,?_,?_⟩
  · intro r i hi
    let j : Fin 11 := ⟨i,by omega⟩
    apply hg j r
    rintro x y ⟨p,q⟩ hp
    obtain ⟨h1,h2,h3⟩ := mem_remove.mp hp
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N^3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.Lift
