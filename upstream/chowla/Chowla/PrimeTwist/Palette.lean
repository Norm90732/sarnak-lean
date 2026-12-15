module

public import Chowla.PrimeTwist.Delete
public import Chowla.CentralLift.Charts
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Choose

/-! # A common integral form after deleting exceptional vertices -/

@[expose] public section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {α ι : Type*} [Fintype ι] {E : Edges α} {P : Finset ℕ} {S : Finset α}
  {Y T : ℝ}

private theorem palette_bound (ι : Type*) [Fintype ι] (k : ℕ) (ht : 2 ≤ T) :
    ((CentralLift.box (T^k) (0 : ι → ℝ)).card:ℝ) ≤ T^((k+3) * Fintype.card ι) := by
  rw [CentralLift.box_card,CentralLift.paletteSize,Nat.cast_pow,pow_mul]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _
  have ht₁ : 1 ≤ T := by linarith
  have hk : 1 ≤ T^k := one_le_pow₀ ht₁
  have hh : (CentralLift.digits (T^k):ℝ) < T^k+1+1 :=
    Nat.ceil_lt_add_one (by linarith)
  have h₃ : (8:ℝ) ≤ T^3 := by
    exact (show (8:ℝ) = 2^3 by norm_num).le.trans (pow_le_pow_left₀ (by norm_num) ht 3)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,pow_add]
  linarith only [hh,hk,mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans hk)]

/-- Extract a single nonzero bounded form whose property holds simultaneously
on many vertices. Both the vertex fraction and the coefficient bound are
explicit powers of the same parameter. -/
theorem common_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (k : ℕ) (H : α → (ι → ℤ) → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m) :
    ∃ (U : Finset α) (m : ι → ℤ), U ⊆ S ∧
      Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card ∧
      m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ ∀ i ∈ U, H i m := by
  classical
  let f := fun i => ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ T^k) ∧ H i m
  obtain ⟨V,hV,hsize,hf⟩ := many_of_supported hl hb ht hm f hs
  have hY : 0 < Y := by
    have hpos : 0 < Y * (P.card:ℝ)^2 := by
      by_contra! h
      obtain ⟨i,hi,_⟩ := hs ∅ (empty_subset _) (by simpa [countEdges] using h)
      exact notMem_empty _ hi
    exact pos_of_mul_pos_left hpos (sq_nonneg _)
  have ht₀ : 0 < T := by linarith
  have hV' : 0 < (V.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hsize) (by positivity)
  unfold f at hf
  choose! m hm₀ hmt hmH using hf
  let A := CentralLift.box (T^k) (0 : ι → ℝ)
  have ha : ∀ i ∈ V, m i ∈ A := by
    intro i hi
    exact CentralLift.mem_box (fun t => by simpa using hmt i hi t)
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos.mp hV')
  have hc : A.card • (Y / T^(3 + (k+3) * Fintype.card ι)) ≤ (V.card:ℝ) := by
    rw [nsmul_eq_mul,← mul_div_assoc,div_le_iff₀ (by positivity),pow_add]
    calc
      _ ≤ T^((k+3) * Fintype.card ι) * (T^3 * (V.card:ℝ)) :=
        mul_le_mul (palette_bound ι k ht) hsize hY.le (by positivity)
      _ = _ := by ring
  obtain ⟨w,_,hw⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to ha ⟨_,ha i hi⟩ hc
  let U := V.filter fun i => m i = w
  have hu : Y ≤ T^(3 + (k+3) * Fintype.card ι) * U.card := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hw
  have hu' : 0 < (U.card:ℝ) := pos_of_mul_pos_right (hY.trans_le hu) (by positivity)
  obtain ⟨j,hj⟩ := card_pos.mp (Nat.cast_pos.mp hu')
  obtain ⟨hj',hw'⟩ := mem_filter.mp hj
  refine ⟨U,w,(filter_subset _ _).trans hV,hu,hw' ▸ hm₀ j hj',hw' ▸ hmt j hj',?_⟩
  intro l h
  obtain ⟨hl',he⟩ := mem_filter.mp h
  exact he ▸ hmH l hl'

end Chowla.PrimeTwist.Spectrum
