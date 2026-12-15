module

public import Chowla.Gram.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transfer from a complete period to a harmonic window

Count all sliding starts, avoiding a coprimality condition between the
block length and the period. The two subwindows have centers X/2 and
2X and radius three.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {W : Waves} {f a : Word} {X u : ℝ}

lemma HasEnvelope.mono {v : ℝ} (he : HasEnvelope W H f q u) (h : u ≤ v) :
    HasEnvelope W H f q v := by
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  exact ⟨M,hm,hp,hb,hv.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))⟩

lemma HasEnvelope.nonneg (he : HasEnvelope W H f q u) (hh : 0 < H) : 0 ≤ u := by
  obtain ⟨M,hm,_,_,hv⟩ := he
  exact nonneg_of_mul_nonneg_right ((pm_nonneg hm).trans hv) (by positivity : 0 < (H:ℝ))

lemma HasEnvelope.use_sliding (he : HasEnvelope W H f q u) (hh : 0 < H) (hq : 0 < q)
    (hX : (q:ℝ) ≤ X/16) : Sliding.Estimate W f X H (4*u) := by
  have hu := he.nonneg hh
  obtain ⟨M,hm,hp,hb,hv⟩ := he
  refine ⟨M,hm,fun z _ => hb z,?_⟩
  intro x hx _
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hx' : 0 ≤ x := by linarith
  have hsub : points x (2*x) ⊆ range ⌈2*x⌉₊ :=
    fun n hn => mem_range.mpr ((mem_Ico.mp hn).2)
  calc
    _ ≤ ∑ z ∈ range ⌈2*x⌉₊, M z :=
      sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hm z)
    _ ≤ (↑⌈2*x⌉₊ + (q:ℝ)) * periodMean q M := range_bound hq hp hm _
    _ ≤ 4*x * ((H:ℝ) * u) := by
      have ht := Nat.ceil_lt_add_one (show 0 ≤ 2*x by positivity)
      exact mul_le_mul (by linarith) hv (pm_nonneg hm) (by positivity)
    _ = _ := by ring

private lemma split_at_center (hx : 0 < X) (ha : InWindow X 4 a) (hz : a 0 = 0) :
    ∃ l r : ℕ, a = cut 0 l a + cut l r a ∧
      InWindow (X/2) 3 (cut 0 l a) ∧ InWindow (2*X) 3 (cut l r a) := by
  let l := ⌊X⌋₊
  let r := ⌈X*16⌉₊
  have hxl : (l:ℝ) ≤ X := Nat.floor_le hx.le
  have hxr : X*16 ≤ (r:ℝ) := Nat.le_ceil _
  have hle : l ≤ r := by exact_mod_cast (show (l:ℝ) ≤ r by linarith)
  have hw (n : ℕ) (hn : a n ≠ 0) : X ≤ (n:ℝ)*16 ∧ (n:ℝ) ≤ X*16 := by
    have h := ha n hn
    norm_num at h
    exact h
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← cut_split (Nat.zero_le _) hle]
    funext n
    by_cases hn : a n = 0
    · simp [cut,hn]
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (h.symm ▸ hz))
    have hu : n ≤ r := by exact_mod_cast (hw n hn).2.trans hxr
    rw [cut,ite_eq_left ⟨hp,hu⟩]
  · intro n hn
    have h : (0 < n ∧ n ≤ l) ∧ a n ≠ 0 := by
      by_cases h : 0 < n ∧ n ≤ l
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : (n:ℝ) ≤ l := by exact_mod_cast h.1.2
    norm_num
    constructor <;> linarith [(hw n h.2).1]
  · intro n hn
    have h : (l < n ∧ n ≤ r) ∧ a n ≠ 0 := by
      by_cases h : l < n ∧ n ≤ r
      · exact ⟨h,by simpa only [cut,ite_eq_left h] using hn⟩
      · simp [cut,h] at hn
    have hn' : X < (n:ℝ) := Nat.lt_of_floor_lt h.1.1
    norm_num
    constructor <;> linarith [(hw n h.2).2]

/-- Explicit loss for harmonic mass over the two subwindows. -/
theorem HasEnvelope.aligned (he : HasEnvelope W (3*H) f q u) (hh : 0 < H) (hq : 0 < q)
    (hqX : (q:ℝ) ≤ X/32) (hX : 64*(H:ℝ) ≤ X)
    (ha : InWindow X 4 a) (hc : W.Aligned H 1 a) :
    ‖ip f a‖ ≤ 3072*u := by
  have hu := he.nonneg (by positivity)
  have hx : 0 < X := lt_of_lt_of_le (by positivity) hX
  obtain ⟨l,r,heq,h₁,h₂⟩ := split_at_center hx ha hc.at_zero
  have hu₁ := (he.use_sliding (by positivity) hq (X := X/2) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem 0 l) le_rfl h₁
  have hu₂ := (he.use_sliding (by positivity) hq (X := 2*X) (by linarith)).aligned
    hh (by linarith) (by positivity) (hc.cut_mem l r) le_rfl h₂
  have heq' : ip f a = ip f (cut 0 l a) + ip f (cut l r a) := by
    rw [ip, ip, ip, ← (ip_summable f h₁.finite).tsum_add (ip_summable f h₂.finite)]
    refine tsum_congr fun n => ?_
    conv_lhs => rw [heq,Pi.add_apply,map_add,mul_add,add_div]
  rw [heq']
  exact (norm_add_le _ _).trans (by linarith only [hu₁,hu₂])

end Chowla.Gram
