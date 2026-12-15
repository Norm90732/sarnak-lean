module

public import Chowla.Witness.Lift

/-! # Splitting a centered mean into residue classes -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Extract Chowla.Reverse Chowla.LinearForms

variable {L N p : ℕ} [NeZero L] {f : ℤ → ℂ}

/-- Sum the centered lift over the complete cyclic group. -/
theorem placed_sum (hf : Supported N f) (hL : 10 * N ≤ L) :
    (∑ x, (placed L f x).re) = ∑ i ∈ Finset.range N, (f i).re := by
  have hval (i : ℕ) (hi : i ∈ Finset.range N) : (i : ZMod L).valMinAbs = (i : ℤ) := by
    have hlt := Finset.mem_range.mp hi
    have hc : Centered L i := ⟨by omega, by omega⟩
    simpa only [Int.cast_natCast] using hc.val
  symm
  refine Finset.sum_of_injOn (fun i : ℕ => (i : ZMod L)) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro i hi j hj he
    have h := congrArg ZMod.valMinAbs he
    change (i : ZMod L).valMinAbs = (j : ZMod L).valMinAbs at h
    rw [hval i hi, hval j hj] at h
    exact Int.ofNat_inj.mp h
  · intro x _ hx
    have hnx : x.valMinAbs ∉ window N := by
      intro hm
      obtain ⟨h₀, h₁⟩ := Finset.mem_Ico.mp hm
      apply hx
      refine ⟨x.valMinAbs.toNat, Finset.mem_range.mpr (by omega), ?_⟩
      change (↑x.valMinAbs.toNat : ZMod L) = x
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h₀, ZMod.coe_valMinAbs]
    simp [placed, hf _ hnx]
  · intro i hi
    rw [placed, hval i hi]

omit [NeZero L] in
theorem sum_strands (hf : Supported N f) (hp : 0 < p) :
    (∑ i ∈ Finset.range N, (f i).re) =
      ∑ a ∈ Finset.range p, ∑ j ∈ Finset.range N, (strand p a f j).re := by
  rw [← Finset.sum_product' (Finset.range p) (Finset.range N)
    (fun a j => (strand p a f j).re)]
  let e : ℕ → ℕ × ℕ := fun i => (i % p, i / p)
  refine Finset.sum_of_injOn e ?_ ?_ ?_ ?_
  · intro x _ y _ he
    have h := congrArg (fun r => r.1 + p * r.2) he
    simpa only [e, Nat.mod_add_div] using h
  · intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
      Finset.mem_range.mpr (lt_of_le_of_lt (Nat.div_le_self _ _) (Finset.mem_range.mp hi))⟩
  · rintro ⟨a, j⟩ haj hne
    have ha := Finset.mem_range.mp (Finset.mem_product.mp haj).1
    change a < p at ha
    have hnj : a + p * j ∉ Finset.range N := by
      intro hlt
      apply hne
      refine ⟨a + p * j, hlt, ?_⟩
      simp only [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left a j hp, Nat.div_eq_of_lt ha, zero_add]
    have hn : ((a : ℤ) + p * (j : ℤ)) ∉ window N := by
      rw [← Nat.cast_mul, ← Nat.cast_add]
      simp only [Finset.mem_range] at hnj
      simp only [window, Finset.mem_Ico]
      omega
    simp only [strand, hf _ hn, Complex.zero_re]
  · intro i _
    simp only [e, strand, ← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]

/-- The zeroth Gowers moment of the lift is the sum of the moments
    of the lifted rows, with all means taken in the same ambient group. -/
theorem placed_zero_moment (hf : Supported N f) (hL : 10 * N ≤ L) (hp : 0 < p) :
    (gowersMoment 0 (placed L f)).re =
      ∑ a ∈ Finset.range p, (gowersMoment 0 (placed L (strand p a f))).re := by
  simp only [gowersMoment, expect_re]
  simp only [Fintype.expect_eq_sum_div_card]
  rw [placed_sum hf hL, sum_strands hf hp, ← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  exact (placed_sum (strand_supported hf (Finset.mem_range.mp ha)) hL).symm

variable {a : ℕ}

/-- The steps capable of joining two points in a length-N window. -/
def short (L : ℕ) [NeZero L] (N : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun h => |h.valMinAbs| < (N : ℤ)

/-- The corresponding set of row increments. -/
def scaled (L : ℕ) [NeZero L] (N p : ℕ) : Finset (ZMod L) :=
  Finset.univ.filter fun k => |(p : ℤ) * k.valMinAbs| < (N : ℤ)

omit [NeZero L] in
theorem short_of_scaled (hp : 0 < p) (k : ℤ) (hk : |(p : ℤ) * k| < (N : ℤ)) :
    |k| < (N : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)] at hk
  exact lt_of_le_of_lt (le_mul_of_one_le_left (abs_nonneg _) (by omega : 1 ≤ (p : ℤ))) hk

theorem short_cast (hL : 10 * N ≤ L) (k : ℤ) (hk : |k| < (N : ℤ)) :
    (k : ZMod L).valMinAbs = k := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hk
  exact Centered.val ⟨by omega, by omega⟩

theorem sum_short_multiples (hL : 10 * N ≤ L) (hp : 0 < p) (F : ℤ → ℝ) :
    (∑ h ∈ short L N with (p : ℤ) ∣ h.valMinAbs, F h.valMinAbs) =
      ∑ k ∈ scaled L N p, F ((p : ℤ) * k.valMinAbs) := by
  have hv (k : ZMod L) (hk : k ∈ scaled L N p) :
      (↑((p : ℤ) * k.valMinAbs) : ZMod L).valMinAbs = (p : ℤ) * k.valMinAbs :=
    short_cast hL _ (Finset.mem_filter.mp hk).2
  symm
  refine Finset.sum_bij (fun k _ => (↑((p : ℤ) * k.valMinAbs) : ZMod L)) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [short, Finset.mem_filter, Finset.mem_univ, true_and, hv k hk]
    exact ⟨(Finset.mem_filter.mp hk).2, dvd_mul_right _ _⟩
  · intro k hk k' hk' he
    have hh := congrArg ZMod.valMinAbs he
    rw [hv k hk, hv k' hk'] at hh
    exact ZMod.injective_valMinAbs (mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) hh)
  · intro h hh
    obtain ⟨hh', k, hk⟩ := Finset.mem_filter.mp hh
    have hs : |h.valMinAbs| < (N : ℤ) := (Finset.mem_filter.mp hh').2
    rw [hk] at hs
    have hk' := short_cast hL k (short_of_scaled hp k hs)
    refine ⟨(k : ZMod L), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hk']; exact hs⟩
    · rw [hk', ← hk, ZMod.coe_valMinAbs]
  · intro k hk
    rw [hv k hk]

omit [NeZero L] in
theorem derivative_zero {G : Type*} [AddCommGroup G] (h : G) :
    multiplicativeDerivative (fun _ : G => 0) h = fun _ => 0 := by
  funext x
  simp [multiplicativeDerivative]

omit [NeZero L] in
theorem gowersMoment_zero {G : Type*} [AddCommGroup G] [Fintype G] (s : ℕ) :
    gowersMoment s (fun _ : G => 0) = 0 := by
  induction s with
  | zero => simp [gowersMoment]
  | succ s ih => simp [gowersMoment, derivative_zero, ih]

theorem strand_moment_succ (hf : Supported N f) (hL : 10 * N ≤ L) (ha : a < p) (s : ℕ) :
    (gowersMoment (s + 1) (placed L (strand p a f))).re =
      (∑ k ∈ scaled L N p, (gowersMoment s (placed L (strand p a
        (multiplicativeDerivative f (p * k.valMinAbs))))).re) / L := by
  rw [gowersMoment, expect_re, Fintype.expect_eq_sum_div_card, ZMod.card]
  congr 1
  have hzero (k : ZMod L) (_ : k ∈ Finset.univ) (hk : k ∉ scaled L N p) :
      (gowersMoment s (multiplicativeDerivative (placed L (strand p a f)) k)).re = 0 := by
    have hn : ¬ |(p : ℤ) * k.valMinAbs| < (N : ℤ) := by simpa [scaled] using hk
    rw [strand_diff_zero hf hL ha hn, gowersMoment_zero, Complex.zero_re]
  rw [← Finset.sum_subset (Finset.subset_univ (scaled L N p)) hzero]
  apply Finset.sum_congr rfl
  intro k hk
  have hks := short_of_scaled (N := N) (by omega : 0 < p) k.valMinAbs (Finset.mem_filter.mp hk).2
  rw [placed_derivative (strand_supported hf ha) hL hks, strand_derivative]

end Chowla.Witness
