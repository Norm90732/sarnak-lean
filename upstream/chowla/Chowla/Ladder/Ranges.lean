module

public import Chowla.Ladder.Slices
public import Chowla.Ladder.Last
public import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Reciprocal masses for two fixed ranges of exponents -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def bins (u v : ℝ) : Finset ℕ := Ioc ⌊u⌋₊ ⌊v⌋₊

variable {u v r a b c d ξ : ℝ} {k j x p : ℕ}

theorem mem_bins (hu : 0 ≤ u) (hv : 0 ≤ v) :
    k ∈ bins u v ↔ u < k ∧ (k:ℝ) ≤ v := by
  rw [bins,mem_Ioc,Nat.floor_lt hu,Nat.le_floor_iff hv]

theorem mass_bins (hu : 1 ≤ u) (hv : u ≤ v) :
    Real.log v - Real.log u - 1 ≤ ∑ k ∈ bins u v, 1 / (k:ℝ) := by
  have ht (n : ℕ) : (harmonic n:ℝ) = ∑ k ∈ Ioc 0 n, 1/(k:ℝ) := by
    have he : Ioc 0 n = Icc 1 n := by ext k; simp only [mem_Ioc,mem_Icc]; omega
    simp only [he,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  let A := ⌊u⌋₊
  let B := ⌊v⌋₊
  have ha : 1 ≤ A := Nat.le_floor (by simpa using hu)
  have hab : A ≤ B := Nat.floor_mono hv
  have hsub : Ioc 0 A ⊆ Ioc 0 B := fun k hk =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans hab⟩
  have hd : Ioc 0 B \ Ioc 0 A = bins u v := by
    change Ioc 0 B \ Ioc 0 A = Ioc A B
    ext k
    simp only [Finset.mem_sdiff,Finset.mem_Ioc]
    omega
  have he : (∑ k ∈ bins u v, 1 / (k:ℝ)) + ∑ k ∈ Ioc 0 A, 1/(k:ℝ) =
      ∑ k ∈ Ioc 0 B, 1/(k:ℝ) := by
    rw [← hd]
    exact sum_sdiff hsub
  rw [← ht,← ht] at he
  have hla : (A:ℝ) ≤ u := Nat.floor_le (le_trans zero_le_one hu)
  have hub : v ≤ (↑(B+1):ℝ) := by push_cast; exact (Nat.lt_floor_add_one _).le
  linarith [harmonic_le_one_add_log A,log_add_one_le_harmonic B,
    Real.log_le_log (by positivity : 0 < (A:ℝ)) hla,
    Real.log_le_log (by linarith : 0 < v) hub]

theorem bins_nonempty (hu : 1 ≤ u) (hv : u ≤ v) (h : 1 < Real.log v - Real.log u) :
    (bins u v).Nonempty := by
  by_contra! he
  have hb := mass_bins hu hv
  rw [he,sum_empty] at hb
  linarith

theorem dyadic_separate (h : k < j) : 2^(k+1) ≤ (2:ℕ)^j :=
  Nat.pow_le_pow_right (by decide) h

theorem separated (hk : 2^k ≤ p ∧ p < 2^(k+1))
    (hj : 2^j ≤ p ∧ p < 2^(j+1)) : k = j := by
  rcases lt_trichotomy k j with h|h|h
  · exact False.elim (hk.2.not_ge ((dyadic_separate h).trans hj.1))
  · exact h
  · exact False.elim (hj.2.not_ge ((dyadic_separate h).trans hk.1))

theorem log_bounds (hk : 2^k ≤ x ∧ x < 2^(k+1)) :
    (k:ℝ)/2 ≤ Real.log x ∧ Real.log x ≤ k+1 := by
  have h₁ : 1/2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₂ : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log (by positivity : (0:ℝ) < 2^k)
    (show (2:ℝ)^k ≤ x by exact_mod_cast hk.1)
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hk.1
  have hu := Real.log_le_log (by positivity : (0:ℝ) < x)
    (show (x:ℝ) ≤ 2^(k+1) by exact_mod_cast hk.2.le)
  rw [Real.log_pow] at hl hu
  push_cast at hu
  exact ⟨by linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k)],
    hu.trans (mul_le_of_le_one_right (by positivity) h₂)⟩

/-- Simultaneous prime estimates for a whole block of dyadic indices. -/
structure Supply (s : Finset ℕ) (ξ : ℝ) : Prop where
  large : ∀ k ∈ s, 2 ≤ k
  grid : ∀ k ∈ s, Grid k ξ
  count : ∀ k ∈ s, ∀ x : ℕ, 2^k ≤ x → CountAt x
  fit : ∀ k ∈ s, 12800 ≤ ξ*(k:ℝ)^2

variable {s : Finset ℕ}

namespace Supply
variable (D : Supply s ξ)
include D

theorem strip_mass (hk : k ∈ s) (hx : 2^k ≤ x ∧ x < 2^(k+1))
    {η : ℝ} (hl : ξ/32 ≤ η) (hu : η ≤ 1) :
    η / (128*k) ≤ mass (strip x η) := by
  have g := D.grid k hk
  have hk' : 2 ≤ k := D.large k hk
  have ha : 1 < (x:ℝ) := by
    have hh : 1 < (2:ℕ)^k := one_lt_pow₀ (by decide) (by omega)
    exact_mod_cast hh.trans_le hx.1
  have hb := Real.log_pos ha
  have hc : 0 < η := lt_of_lt_of_le (by linarith [g.pos]) hl
  have h₁ : 100 / (Real.log x)^2 ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    have hs := pow_le_pow_left₀ (by positivity) (log_bounds hx).1 2
    linarith [D.fit k hk,mul_le_mul_of_nonneg_left hs g.pos.le,
      mul_le_mul_of_nonneg_right hl (sq_nonneg (Real.log x))]
  have h₂ : 64*Real.log x ≤ 128 * (k:ℝ) := by
    have ht : 2 ≤ (k:ℝ) := by exact_mod_cast hk'
    linarith [(log_bounds hx).2]
  exact (div_le_div_of_nonneg_left hc.le (by positivity) h₂).trans
    (strip_lower ha (D.count k hk x hx.1) hu h₁)

theorem broad_mass (hk : k ∈ s) :
    1/(128*k) ≤ mass (row 1 k) := by
  have hh : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  exact D.strip_mass hk ⟨le_rfl,hh⟩ (by linarith [(D.grid k hk).le]) le_rfl

theorem narrow_mass (hk : k ∈ s) (hx : x ∈ group ξ k) :
    ξ/(4096*k) ≤ mass (narrow ξ x) := by
  have h := D.strip_mass hk ((D.grid k hk).inside hx) le_rfl
    (by linarith [(D.grid k hk).le] : ξ/32 ≤ 1)
  exact le_trans (le_of_eq (by ring)) h

theorem groups : Set.PairwiseDisjoint (↑s) (group ξ) := by
  intro i hi j hj hij
  refine disjoint_left.mpr fun x hx hy => ?_
  exact hij (separated ((D.grid i hi).inside hx) ((D.grid j hj).inside hy))

theorem chips : Set.PairwiseDisjoint (↑(s.biUnion (group ξ))) (narrow ξ) := by
  intro x hx y hy hxy
  obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  by_cases he : k = j
  · subst j
    exact (D.grid k hk).disjoint hx hy hxy
  · refine disjoint_left.mpr fun p hp hq => ?_
    exact he (separated ((D.grid k hk).prime_inside hx hp) ((D.grid j hj).prime_inside hy hq))

theorem broad_partition (hs : s.Nonempty) :
    Partition (s.biUnion (row 1)) s (row 1) :=
  ⟨hs,fun _ _ _ _ h => row_disjoint 1 h,rfl,fun k hk => by
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    exact lt_of_lt_of_le (by positivity) (D.broad_mass hk)⟩

theorem narrow_partition (hs : s.Nonempty) :
    Partition ((s.biUnion (group ξ)).biUnion (narrow ξ)) (s.biUnion (group ξ)) (narrow ξ) := by
  refine ⟨?_,D.chips,rfl,?_⟩
  · obtain ⟨k,hk⟩ := hs
    have h₁ := slices_pos (D.grid k hk).pos
    exact ⟨edge k ξ 0,mem_biUnion.mpr ⟨k,hk,mem_image_of_mem _ (mem_range.mpr h₁)⟩⟩
  · intro x hx
    obtain ⟨k,hk,hx⟩ := mem_biUnion.mp hx
    have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
    have hξ := (D.grid k hk).pos
    exact lt_of_lt_of_le (by positivity) (D.narrow_mass hk hx)

theorem broad_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass (s.biUnion (row 1)) := by
  rw [(D.broad_partition hs).mass_eq,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  rw [← div_mul_eq_div_div,mul_comm (k:ℝ)]
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_right (by norm_num : (128:ℝ) ≤ 4096) (Nat.cast_nonneg k)))
      (D.broad_mass hk)

theorem narrow_total (hs : s.Nonempty) :
    (∑ k ∈ s, 1/(k:ℝ)) / 4096 ≤ mass ((s.biUnion (group ξ)).biUnion (narrow ξ)) := by
  rw [(D.narrow_partition hs).mass_eq,sum_biUnion D.groups,Finset.sum_div]
  refine sum_le_sum fun k hk => ?_
  have hkp : 0 < k := lt_of_lt_of_le (by decide) (D.large k hk)
  have g := D.grid k hk
  calc
    _ ≤ (slices ξ:ℝ) * (ξ/(4096*k)) := by
      rw [← div_mul_eq_div_div,← mul_div_assoc,mul_comm (k:ℝ)]
      exact div_le_div_of_nonneg_right (slices_ge g.pos) (by positivity)
    _ = ∑ _ ∈ group ξ k, ξ/(4096*k) := by rw [sum_const,nsmul_eq_mul,g.card]
    _ ≤ _ := sum_le_sum fun _ hx => D.narrow_mass hk hx

end Supply
end Chowla.Ladder
