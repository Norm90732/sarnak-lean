module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped BigOperators

/-- A nonempty residue class in an interval, indexed from its first point. -/
theorem slice {S : Finset ℕ} {m r : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (hs : (S.filter fun t => t % m = r).Nonempty) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      S.filter (fun t => t % m = r) = (range n).image (fun i => B+m*i) := by
  let T := S.filter fun t => t % m = r
  let B := T.min' hs
  let C := T.max' hs
  have hb : B ∈ T := T.min'_mem hs
  have hc : C ∈ T := T.max'_mem hs
  have hB := mem_filter.mp hb
  have hC := mem_filter.mp hc
  have hbc : B ≤ C := T.min'_le _ hc
  have hmem (i : ℕ) (hi : i ≤ (C-B)/m) : B+m*i ∈ T := by
    have hu := (Nat.le_div_iff_mul_le hm).mp hi
    rw [mul_comm] at hu
    refine mem_filter.mpr ⟨hS B hB.1 C hC.1 _ (by omega) (by omega),?_⟩
    simpa [Nat.add_mul_mod_self_left] using hB.2
  refine ⟨B,(C-B)/m + 1,hB.1,Nat.succ_pos _,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using (mem_filter.mp (hmem ((C-B)/m) le_rfl)).1
  ext t
  constructor
  · intro ht
    have hl : B ≤ t := T.min'_le _ ht
    have hu : t ≤ C := T.le_max' _ ht
    have hd : m ∣ t-B := (Nat.modEq_iff_dvd' hl).mp
      (hB.2.trans (mem_filter.mp ht).2.symm)
    refine mem_image.mpr ⟨(t-B)/m,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hu _))),?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hmem i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- Removing a bounded periodic factor costs only the period; no interval
endpoints are rounded, and the center is in the original interval. -/
theorem strip {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    {ψ F : ℕ → ℂ} (hψ : Function.Periodic ψ m) (hψ' : ∀ i, ‖ψ i‖ ≤ 1)
    {v : ℝ} (hv : 0 < v) (hh : v ≤ ‖∑ i ∈ S, ψ i * F i‖) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      v ≤ m * ‖∑ i ∈ range n, F (B+m*i)‖ := by
  let t (r : ℕ) := ∑ i ∈ S with i % m = r, ψ i * F i
  have eq : ∑ r ∈ range m, t r = ∑ i ∈ S, ψ i * F i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hm)) _
  obtain ⟨r,_,hr⟩ := exists_max_image (range m) (fun j => ‖t j‖)
    ⟨0,mem_range.mpr hm⟩
  have hvt : v ≤ m * ‖t r‖ := calc
    _ ≤ ‖∑ r ∈ range m, t r‖ := eq.symm ▸ hh
    _ ≤ ∑ j ∈ range m, ‖t j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range m, ‖t r‖ := sum_le_sum hr
    _ = _ := by simp
  have hs : (S.filter fun i => i % m = r).Nonempty := by
    by_contra! h
    simp [t,h] at hvt
    exact hv.not_ge hvt
  obtain ⟨B,n,hB,hn,hC,hT⟩ := slice hm hS hs
  refine ⟨B,n,hB,hn,hC,hvt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h₁ : t r = ψ B * ∑ i ∈ range n, F (B+m*i) := by
    unfold t
    rw [hT,sum_image, mul_sum]
    · apply sum_congr rfl
      intro i _
      have h := hψ.nat_mul i B
      rw [Nat.cast_id,mul_comm i m] at h
      rw [h]
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)
  rw [h₁,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ' B)

end Chowla.Pair
