module

public import Chowla.Gram.Grid
public import Chowla.Sieve.PrimeCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A dense narrow strip somewhere in each dyadic prime band

The elementary lower bound on the number of primes in [YM,2YM) gives a
dense strip of relative width at most 2^ξ, with base Y(M+i) for some i<M.
This does not prescribe the location of the strip.
-/

@[expose] public section
noncomputable section
open Filter Finset
open Real (log)

namespace Chowla.Paper.Pigeonhole
open Law (primes mem_primes)
open Gram (strip)

/-- Enough primes before deletion of the divisors of the block length. -/
def Good (ξ : ℝ) (x : ℕ) : Prop :=
  (x:ℝ)*ξ ≤ 32*(strip x ξ).card*log x

structure Mesh (ξ : ℝ) (M : ℕ) : Prop where
  two : 2 ≤ M
  cost : (M:ℝ)*ξ ≤ 2
  cover : (M:ℝ) + 1 ≤ M*(2:ℝ)^ξ

variable {ξ : ℝ} {M Y : ℕ}

lemma mesh (hξ : 0 < ξ) (hu : ξ ≤ 1/2) : ∃ M : ℕ, Mesh ξ M := by
  let M := ⌊2/ξ⌋₊
  have hm : (M:ℝ)*ξ ≤ 2 := (le_div_iff₀ hξ).mp (Nat.floor_le (by positivity))
  have hm' : 3/2 ≤ (M:ℝ)*ξ := by
    have ht := (div_lt_iff₀ hξ).mp (Nat.lt_floor_add_one (2/ξ))
    change 2 < ((M:ℝ)+1)*ξ at ht
    linarith only [ht,hu]
  refine ⟨M, Nat.le_floor ((le_div_iff₀ hξ).mpr (by push_cast; linarith)), hm, ?_⟩
  have hl : 2/3 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have he := (add_le_add_left (mul_le_mul_of_nonneg_right hl hξ.le) 1).trans
    (Real.add_one_le_exp (log 2*ξ))
  linarith only [hm', mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) M)]

private lemma cover_one (hm : Mesh ξ M) (hy : 2 ≤ Y) {p : ℕ}
    (hp : p ∈ primes (Y*M)) : ∃ i ∈ range M, p ∈ strip (Y*(M+i)) ξ := by
  have hy' : 0 < Y := by omega
  obtain ⟨⟨hl,hu⟩,hprime⟩ := mem_primes.mp hp
  have hd : M ≤ p/Y := (Nat.le_div_iff_mul_le hy').mpr (by rwa [mul_comm])
  have ht : p/Y < 2*M := (Nat.div_lt_iff_lt_mul hy').mpr
    (by rw [mul_assoc, mul_comm M]; exact hu)
  let i := p/Y-M
  have hi : M+i=p/Y := by unfold i; omega
  have hm2 := hm.two
  have hz : Y*(M+i) ≤ p := by rw [hi,mul_comm]; exact Nat.div_mul_le_self p Y
  have hz' : Y*(M+i) < p := by
    refine hz.lt_of_ne fun he => ?_
    have hu' : Y < p := by rw [← he]; exact lt_mul_of_one_lt_right hy' (by omega)
    exact (hprime.eq_one_or_self_of_dvd Y (by rw [← he]; exact dvd_mul_right _ _)).elim
      (by omega) (ne_of_lt hu')
  have ha : p < Y*(M+i)+Y := by
    rw [hi, ← Nat.mul_succ, mul_comm]
    exact (Nat.div_lt_iff_lt_mul hy').mp (Nat.lt_succ_self _)
  have hdy : p < 2*(Y*(M+i)) := by
    have := Nat.le_mul_of_pos_right Y (show 0 < M+i by omega)
    omega
  refine ⟨i,mem_range.mpr (by unfold i; omega), mem_filter.mpr
    ⟨mem_primes.mpr ⟨⟨hz'.le,hdy⟩,hprime⟩,hz',?_⟩⟩
  apply lt_of_lt_of_le (Nat.cast_lt (α:=ℝ) |>.mpr ha)
  push_cast
  have he : 1 ≤ (2:ℝ)^ξ := by
    by_contra! h
    have := mul_lt_mul_of_pos_left h (by positivity : 0 < (M:ℝ))
    linarith [hm.cover]
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) i)
  have hb : (M:ℝ)+i+1 ≤ (M+i)*(2:ℝ)^ξ := by linarith [hm.cover]
  linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) Y)]


private lemma largest (hm : Mesh ξ M) (hy : 2 ≤ Y) :
    ∃ i ∈ range M, (primes (Y*M)).card ≤ M*(strip (Y*(M+i)) ξ).card := by
  classical
  let F (i : ℕ) := strip (Y*(M+i)) ξ
  have hs : primes (Y*M) ⊆ (range M).biUnion F := fun _ hp =>
    mem_biUnion.mpr (cover_one hm hy hp)
  have hm2 := hm.two
  obtain ⟨i,hi,hmax⟩ := exists_max_image (range M) (fun i => (F i).card)
    ⟨0,mem_range.mpr (by omega)⟩
  refine ⟨i,hi,(card_le_card hs).trans (card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _j ∈ range M, (F i).card := sum_le_sum hmax
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

lemma strip_somewhere (hm : Mesh ξ M) (hξ : 0 < ξ) (hy : 2 ≤ Y)
    (hc : (↑(Y*M):ℝ) ≤ 8*log (↑(Y*M):ℝ)*(primes (Y*M)).card) :
    ∃ i : Fin M, Good ξ (Y*(M+i.val)) := by
  obtain ⟨i,hi,h⟩ := largest hm hy
  have hi' := mem_range.mp hi
  have hm2 := hm.two
  have hy' : 0 < Y := by omega
  have hm' : 0 < M := by omega
  let S := strip (Y*(M+i)) ξ
  have hlo : Y*M ≤ Y*(M+i) := Nat.mul_le_mul_left _ (by omega)
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hy' hm') : 0 < (↑(Y*M):ℝ))
    (Nat.cast_le.mpr hlo)
  have hlog' : 0 ≤ log (↑(Y*M):ℝ) := Real.log_nonneg
    (by exact_mod_cast (Nat.mul_pos hy' hm'))
  have hcnt : (Y:ℝ) ≤ 8*S.card*log (↑(Y*(M+i)):ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hm' : 0 < (M:ℝ))
    rw [← Nat.cast_mul]
    apply hc.trans
    have ht : ((primes (Y*M)).card:ℝ) ≤ (M:ℝ)*S.card := by exact_mod_cast h
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 8*log (↑(Y*M):ℝ) by positivity),
      mul_le_mul_of_nonneg_right hlog (show 0 ≤ (M:ℝ)*S.card by positivity)]
  have hu : (↑(Y*(M+i)):ℝ)*ξ ≤ 4*Y := by
    have hil : (i:ℝ) ≤ M := Nat.cast_le.mpr hi'.le
    have hz : ((M:ℝ)+i)*ξ ≤ 4 := by linarith [hm.cost,mul_le_mul_of_nonneg_right hil hξ.le]
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α:=ℝ) Y)]
  refine ⟨⟨i,hi'⟩,?_⟩
  change (↑(Y*(M+i)):ℝ)*ξ ≤ 32*S.card*log (↑(Y*(M+i)):ℝ)
  linarith only [hcnt,hu]

end Chowla.Paper.Pigeonhole
