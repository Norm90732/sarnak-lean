module

public import Chowla.Lift.Kernel

/-!
# Deleting all vertices with a local witness

An ordered pair of prime labels determines at most one neighbor of a given
vertex. On a balanced graph, deleting a vertex therefore costs at most twice
the number of ordered pairs of labels. If every sufficiently large induced
graph contains a witness, the full graph has many witnesses.
-/

@[expose] public section
open Finset Chowla.Lift
namespace Chowla.PrimeTwist.Spectrum

variable {ι : Type*} {E : Edges ι} {P : Finset ℕ} {S : Finset ι}
  {Y T : ℝ}

private theorem mass_rows_le (h : Labelling E P) (U V : Finset ι) :
    countEdges E U V ≤ U.card * (P.card:ℝ)^2 := by
  classical
  rw [count_rows]
  calc
    _ ≤ ∑ _i ∈ U, (P.card:ℝ)^2 := sum_le_sum fun i _ => by exact_mod_cast h.row_le V i
    _ = _ := by rw [sum_const,nsmul_eq_mul]

private theorem mass_symm (h : Balanced E) (U V : Finset ι) :
    countEdges E U V = countEdges E V U := by
  unfold countEdges
  rw [sum_comm]
  exact congrArg Nat.cast (sum_congr rfl fun j _ => sum_congr rfl fun i _ => h.card i j)

private theorem mass_partition (E : Edges ι) (U V : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E U V =
      countEdges E (U.filter f) V + countEdges E (U.filter fun i => ¬ f i) V := by
  unfold countEdges
  rw [← Nat.cast_add, sum_filter_add_sum_filter_not]

theorem delete_bound (hl : Labelling E P) (hb : Balanced E) (S : Finset ι)
    (f : ι → Prop) [DecidablePred f] :
    countEdges E S S ≤ 2 * (S.filter f).card * (P.card:ℝ)^2 +
      countEdges E (S.filter fun i => ¬ f i) (S.filter fun i => ¬ f i) := by
  let U := S.filter f
  let V := S.filter fun i => ¬ f i
  have h₁ : countEdges E S S = countEdges E U S + countEdges E V S :=
    mass_partition E S S f
  have h₂ : countEdges E V S = countEdges E U V + countEdges E V V :=
    (mass_symm hb V S).trans (mass_partition E S V f)
  change countEdges E S S ≤ 2 * U.card * (P.card:ℝ)^2 + countEdges E V V
  rw [h₁,h₂]
  linarith only [mass_rows_le hl U S,mass_rows_le hl U V]

/-- If every subset retaining at least a fraction `T⁻²` of the reference mass
contains a witness, there are at least `Y / T³` vertices with witnesses. -/
theorem many_of_supported (hl : Labelling E P) (hb : Balanced E)
    (ht : 2 ≤ T) (hm : Y * (P.card:ℝ)^2 ≤ T * countEdges E S S)
    (f : ι → Prop)
    (hs : ∀ U ⊆ S, Y * (P.card:ℝ)^2 ≤ T^2 * countEdges E U U → ∃ i ∈ U, f i) :
    ∃ V ⊆ S, Y ≤ T^3 * V.card ∧ ∀ i ∈ V, f i := by
  classical
  let U := S.filter fun i => ¬ f i
  let V := S.filter f
  have ht₀ : 0 ≤ T := by linarith
  have hu : T^2 * countEdges E U U < Y * (P.card:ℝ)^2 := by
    apply lt_of_not_ge
    intro h
    obtain ⟨i,hi,hf⟩ := hs U (filter_subset _ _) h
    exact (mem_filter.mp hi).2 hf
  have hu' : 2*T * countEdges E U U < Y * (P.card:ℝ)^2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2*T ≤ T^2 by nlinarith) (by unfold countEdges; positivity)) hu
  have hd : countEdges E S S ≤ 2 * V.card * (P.card:ℝ)^2 + countEdges E U U :=
    delete_bound hl hb S f
  have hy : Y ≤ 4*T * V.card := by
    by_contra! hn
    linarith only [hm,hu',mul_le_mul_of_nonneg_left hd ht₀,
      mul_le_mul_of_nonneg_right hn.le (sq_nonneg (P.card:ℝ))]
  refine ⟨V, filter_subset _ _, hy.trans ?_, fun i hi => (mem_filter.mp hi).2⟩
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by nlinarith) ht₀

end Chowla.PrimeTwist.Spectrum
