module

public import Chowla.CentralLift.Colors

/-! # Initial clusters from two-step walks grouped by horizontal sum -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift.System

variable {α ι : Type*} (F : System α ι)
variable {E : Edges α} {Y σ t : ℝ} {U : Finset α}


variable [Fintype α] [DecidableEq α]



def seeds (U : Finset α) (σ : ℝ) (r : ℕ) : Finset α :=
  U.filter fun u => F.reached r F.initial (σ*F.N) u

def available (U : Finset α) (σ Y : ℝ) : Finset ℕ :=
  F.P.filter fun r => 4 * σ * Y ≤ ((seeds F U σ r).card : ℝ)

omit [Fintype α] [DecidableEq α] in
theorem seeds_sum (U : Finset α) (σ : ℝ) :
    (( (U ×ˢ F.P).filter fun z => F.reached z.2 F.initial (σ*F.N) z.1).card : ℝ) =
      ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) := by
  simp only [seeds,card_filter,sum_product,Nat.cast_sum]
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
theorem seeds_upper (hY : 0 ≤ Y) (hu : (U.card : ℝ) ≤ 2*Y) (hσ : 0 ≤ σ) :
    ∑ r ∈ F.P, ((seeds F U σ r).card : ℝ) ≤
      2*Y*((available F U σ Y).card : ℝ) + 4*σ*Y*F.N := by
  let f := fun r => ((seeds F U σ r).card : ℝ)
  let s := available F U σ Y
  rw [← sum_filter_add_sum_filter_not F.P (fun r => r ∈ s) f]
  apply add_le_add
  · have hs : s ⊆ F.P := filter_subset _ _
    have h : (F.P.filter fun r => r ∈ s) = s := by
      ext r; simp [and_iff_right_of_imp (show r ∈ s → r ∈ F.P from fun hr => hs hr)]
    rw [h]
    exact (sum_le_sum (g := fun _ => 2*Y) (fun r _ =>
      (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hu)).trans
        (le_of_eq (by simp [s,mul_comm]))
  · calc
      _ ≤ ∑ _ ∈ F.P.filter (fun r => r ∉ s), 4*σ*Y := by
        refine sum_le_sum fun r hr => ?_
        obtain ⟨hp,hn⟩ := mem_filter.mp hr
        exact le_of_not_ge (fun h => hn (mem_filter.mpr ⟨hp,h⟩))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)

theorem total_upper (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hσ : 0 ≤ σ) (U : Finset α) :
    ∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ) ≤
      (2 * Y * ((available F U σ Y).card : ℝ) + 4 * σ * Y * F.N) * F.N^2 +
        2 * F.J₀ * σ * Y * F.N^3 := by
  let good := fun z : Pt α => F.reached z.2 F.initial (σ * F.N) z.1
  have hY0 : 0 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card α)]
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  rw [← sum_filter_add_sum_filter_not (U ×ˢ F.P) good]
  apply add_le_add _ (rare_pairs F he hs hY hσ _ (fun z hz => (mem_filter.mp hz).2))
  calc
    _ ≤ ∑ _ ∈ (U ×ˢ F.P).filter good, F.N^2 := by
      apply sum_le_sum
      intro z _
      have h : (pairs F.pos E z).card ≤ F.P.card^2 := by
        rw [pairs,offDiag_card,sq]
        exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (adj_bound F.pos he.1 _) (adj_bound F.pos he.1 _))
      unfold P at h
      unfold N Frame.N
      exact_mod_cast h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul, seeds_sum F]
      exact mul_le_mul_of_nonneg_right (seeds_upper F hY0 hu hσ) (sq_nonneg _)

/-- The labels from which one may start at at least 4σY vertices.
The loss t³/4 is measured against the current, already pruned, graph. -/
theorem many_starts (he : F.Respects E) (hs : F.base ≤ F.limit)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (hY0 : 0 < Y)
    (hN : 0 < F.N) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (hU : t*Y ≤ U.card)
    (W : Finset α) (hdeg : ∀ u ∈ U, t * F.N^2 ≤ (row E W u).card)
    (hsmall : 24 * (1 + F.J₀) * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N) :
    (t^3/4)*F.N ≤ ((available F U σ Y).card : ℝ) := by
  have hu : (U.card : ℝ) ≤ 2*Y := (Nat.cast_le.mpr (card_le_univ U)).trans hY
  have hlo := total_lower F.pos he.1 hN hU hu ht W hdeg
  have hhi := total_upper F he hs hY hσ U
  have h1 := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ Y * F.N^3 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hlarge (show 0 ≤ Y * F.N^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < Y * F.N^2 by positivity)
  have hh : 0 ≤ (F.J₀:ℝ) * σ * Y * F.N^3 := by positivity
  change t^3 * Y * F.N^3 ≤ (∑ z ∈ U ×ˢ F.P, ((pairs F.pos E z).card : ℝ)) + 2*Y*F.N^2 at hlo
  have hh' : 0 ≤ σ * Y * F.N^3 := by positivity
  linarith only [hlo,hhi,h1,h2,hh,hh']

end Chowla.CentralLift.System
