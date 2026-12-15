module

public import Chowla.Bins.Dense
public import Chowla.Entropy.Slot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slots of prescribed mass with deterministic cutoffs

Accumulate dyadic bands. The increments of the double logarithm
telescope, so the upper cutoff can be fixed before any bin is chosen.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Chowla.Entropy
namespace Chowla.Bins

variable {n Y : ℕ} {A B Z v : ℝ} {s t : Slot}

theorem Admissible.weaken {a z : ℝ} (h : Admissible n A Z s)
    (ha : a ≤ A) (hz : Z ≤ z) : Admissible n a z s :=
  ⟨fun i => ha.trans (h.lo i), fun i p hp => (h.hi i p hp).trans_le hz,
    h.narrow, h.size, h.cap⟩

theorem Admissible.disjoint (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (i : s.Label) (j : t.Label) : Disjoint (s.bin i).S (t.bin j).S :=
  disjoint_left.mpr fun p hp hq =>
    (hs.hi i p hp).not_ge ((ht.lo j).trans ((t.bin j).lo p hq))

theorem Admissible.append (hs : Admissible n A B s) (ht : Admissible n B Z t)
    (hab : A ≤ B) (hbz : B ≤ Z) :
    ∃ u : Slot, u.V = s.V + t.V ∧ Admissible n A Z u := by
  let b : s.Label ⊕ t.Label → Bin := Sum.elim s.bin t.bin
  have hd (i j : s.Label ⊕ t.Label) (hne : i ≠ j) : Disjoint (b i).S (b j).S := by
    cases i with
    | inl i =>
      cases j with
      | inl j => exact s.disj i j (fun e => hne (congrArg _ e))
      | inr j => exact hs.disjoint ht i j
    | inr i =>
      cases j with
      | inl j => exact (hs.disjoint ht j i).symm
      | inr j => exact t.disj i j (fun e => hne (congrArg _ e))
  have hf (i : s.Label ⊕ t.Label) : Fits n A Z (b i) := by
    cases i with
    | inl i => exact (hs.weaken le_rfl hbz).fits i
    | inr i => exact (ht.weaken hab le_rfl).fits i
  have he : (∑ i, (b i).mass) = s.V + t.V := by
    rw [Fintype.sum_sum_type]
    rfl
  obtain ⟨u,hu,hf⟩ := pack b hd hf (he.symm ▸ add_pos s.V_pos t.V_pos)
  exact ⟨u,hu.trans he,hf⟩

/-- Stop accumulating bins once the requested mass is reached. -/
theorem Admissible.trim (hs : Admissible n A Z s) (hv : 0 < v) (h : v ≤ s.V) :
    ∃ t : Slot, v ≤ t.V ∧ t.V ≤ v + 1 ∧ Admissible n A Z t := by
  have aux (I : Finset s.Label) (hI : v ≤ ∑ i ∈ I, (s.bin i).mass) :
      ∃ J : Finset s.Label, v ≤ ∑ i ∈ J, (s.bin i).mass ∧
        (∑ i ∈ J, (s.bin i).mass) ≤ v + 1 := by
    induction I using Finset.induction_on with
    | empty => rw [sum_empty] at hI; exact (hv.not_ge hI).elim
    | @insert i I hi ih =>
      by_cases h' : v ≤ ∑ j ∈ I, (s.bin j).mass
      · exact ih h'
      refine ⟨insert i I, hI, ?_⟩
      rw [sum_insert hi]
      linarith only [h', (s.bin i).mass_le_one]
  obtain ⟨J,hlo,hhi⟩ := aux univ h
  let b : ↥J → Bin := fun i => s.bin i.val
  have he : (∑ i, (b i).mass) = ∑ i ∈ J, (s.bin i).mass :=
    sum_coe_sort J (fun i => (s.bin i).mass)
  obtain ⟨t,ht,hf⟩ := pack b
    (fun i j h => s.disj _ _ fun he => h (Subtype.ext he)) (fun i => hs.fits i.val)
    (hv.trans_le (hlo.trans_eq he.symm))
  rw [← he, ← ht] at hlo hhi
  exact ⟨t,hlo,hhi,hf⟩

private theorem log_increment (d : Shell.Large n Y) :
    Real.log (Real.log (2 * (Y : ℝ))) - Real.log (Real.log Y) ≤
      32 * (1 / (32 * Real.log Y)) := by
  have hY := Shell.pos d
  have hlog : 0 < Real.log Y := by linarith only [Shell.log_lower d]
  have h2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  rw [Real.log_mul (by norm_num) hY.ne', ← Real.log_div (by positivity) hlog.ne']
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  field_simp
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Total mass on consecutive complete dyadic bands. -/
theorem accumulated (d : Shell.Large n Y) (k : ℕ) :
    ∃ s : Slot, Real.log (Real.log ((Y : ℝ) * 2^(k+1))) - Real.log (Real.log Y) ≤
      32 * s.V ∧ Admissible n Y ((Y : ℝ) * 2^(k+1)) s := by
  induction k with
  | zero =>
    obtain ⟨s,hm,hs⟩ := Shell.exists_slot d
    rw [pow_one, mul_comm (Y : ℝ)]
    exact ⟨s,(log_increment d).trans (mul_le_mul_of_nonneg_left hm (by norm_num)),hs⟩
  | succ k ih =>
    obtain ⟨s,hms,hs⟩ := ih
    let D := Y * 2^(k+1)
    have hYD : Y ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
    have hYD' : (Y : ℝ) ≤ D := by exact_mod_cast hYD
    have hD : (D : ℝ) = (Y : ℝ) * 2^(k+1) := by unfold D; push_cast; rfl
    have d' : Shell.Large n D := ⟨d.hn,d.hY.trans hYD,d.hnY.trans hYD'⟩
    obtain ⟨t,hmt,ht⟩ := Shell.exists_slot d'
    rw [← hD] at hms hs
    obtain ⟨u,hu,hf⟩ := hs.append ht hYD' (by linarith only [Shell.pos d'])
    have he : (Y : ℝ) * 2^(k+1+1) = 2 * (D : ℝ) := by
      rw [pow_succ _ (k+1), ← mul_assoc, ← hD, mul_comm]
    rw [he]
    refine ⟨u,?_,hf⟩
    rw [hu]
    linarith only [hms, hmt, log_increment d']

private theorem ceiling_cost (hA : 200^4 ≤ A) (hv : 1 ≤ v) :
    2 * (⌈A⌉₊ : ℝ) ^ Real.exp (32*v) ≤ A ^ Real.exp (34*v) := by
  have hA0 : 0 < A := by linarith
  have hA2 : 2 ≤ A := by linarith
  have hB0 : 0 < (⌈A⌉₊ : ℝ) := hA0.trans_le (Nat.le_ceil A)
  have hB : (⌈A⌉₊ : ℝ) ≤ A^2 := by
    nlinarith only [hA2, Nat.ceil_lt_add_one hA0.le]
  have hlB := Real.log_le_log hB0 hB
  rw [Real.log_pow, Nat.cast_ofNat] at hlB
  have hlA : 0 < Real.log A := Real.log_pos (by linarith)
  have he1 : 1 ≤ Real.exp (32*v) := Real.one_le_exp (by linarith)
  have he2 : 3 ≤ Real.exp (2*v) := by linarith only [hv, Real.add_one_le_exp (2*v)]
  rw [Real.le_rpow_iff_log_le (by positivity) hA0,
    Real.log_mul (by norm_num) (by positivity), Real.log_rpow hB0,
    show 34*v = 32*v + 2*v by ring, Real.exp_add]
  calc
    _ ≤ Real.exp (32*v) * Real.log A + Real.exp (32*v) * (2 * Real.log A) :=
      add_le_add ((Real.log_le_log (by norm_num) hA2).trans
        (le_mul_of_one_le_left hlA.le he1))
        (mul_le_mul_of_nonneg_left hlB (Real.exp_pos _).le)
    _ = Real.exp (32*v) * 3 * Real.log A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left he2 (Real.exp_pos _).le) hlA.le

/-- Construct a slot of prescribed mass. All primes lie below the indicated
deterministic cutoff, and every bin has a narrow range and a small cap. -/
theorem exists_slot_bounded (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ s.V ≤ v+1 ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  let B := ⌈A⌉₊
  have hAB : A ≤ B := Nat.le_ceil _
  have hB : 200^4 ≤ B := by exact_mod_cast hA.trans hAB
  have d : Shell.Large n B := ⟨hn,hB,hnA.trans hAB⟩
  have hB0 := Shell.pos d
  have hB1 : 1 ≤ (B : ℝ) := by linarith
  have hlog : 0 < Real.log B := by linarith only [Shell.log_lower d]
  let T := (B : ℝ) ^ Real.exp (32*v)
  have hBT : (B : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hB1
      (Real.one_le_exp (by linarith : 0 ≤ 32*v))
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near ((one_le_div hB0).mpr hBT)
    (by norm_num : (1 : ℝ) < 2)
  have hlo : T ≤ (B : ℝ) * 2^(k+1) := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hB0).mp hk').le
  have hhi : (B : ℝ) * 2^(k+1) ≤ A ^ Real.exp (34*v) := by
    apply le_trans _ (ceiling_cost hA hv)
    calc
      _ = 2 * (2^k * (B : ℝ)) := by rw [pow_succ]; ring
      _ ≤ 2 * T := mul_le_mul_of_nonneg_left ((le_div_iff₀ hB0).mp hk) (by norm_num)
  obtain ⟨s,hm,hs⟩ := accumulated d k
  have hlogT : Real.log T = Real.exp (32*v) * Real.log B := Real.log_rpow hB0 _
  have hT : 0 < Real.log T := hlogT.symm ▸ mul_pos (Real.exp_pos _) hlog
  have hmax := Real.log_le_log hT (Real.log_le_log (hB0.trans_le hBT) hlo)
  rw [hlogT, Real.log_mul (Real.exp_pos _).ne' hlog.ne', Real.log_exp] at hmax
  exact (hs.weaken hAB hhi).trim (by linarith only [hv]) (by linarith only [hm,hmax])

theorem exists_slot (hn : 2 ≤ n) (hA : 200^4 ≤ A)
    (hnA : 4096 * (n : ℝ)^4 ≤ A) (hv : 1 ≤ v) :
    ∃ s : Slot, v ≤ s.V ∧ Admissible n A (A ^ Real.exp (34*v)) s := by
  obtain ⟨s,hlo,_,hs⟩ := exists_slot_bounded hn hA hnA hv
  exact ⟨s,hlo,hs⟩

end Chowla.Bins
