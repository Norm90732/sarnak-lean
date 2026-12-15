module

public import Chowla.GRH.Statement
public import ErdosGRH.Bridge.Defs

/-! # From primitive Dirichlet GRH to nonvanishing at every level

On the open right half-plane, the extra Euler factors introduced by increasing
the level are nonzero. Thus any zero to the right of the critical line would
give a nontrivial zero of the primitive character there.
-/

@[expose] public section

namespace Chowla
open DirichletCharacter

private theorem GRH.trivialZeros_nonpos {q : ℕ} (χ : DirichletCharacter ℂ q)
    {n : ℤ} (hn : n ∈ GRH.trivialZeros χ) : n ≤ 0 := by
  unfold GRH.trivialZeros at hn
  split_ifs at hn <;> obtain ⟨k, rfl⟩ := hn <;> omega

private theorem GRH.eulerFactor_ne_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    1 - χ p * (p : ℂ) ^ (-s) ≠ 0 := by
  have hlt : ‖χ p * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans_lt ?_
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hs)
  refine sub_ne_zero_of_ne fun h ↦ ?_
  rw [← h, norm_one] at hlt
  exact (lt_irrefl _) hlt

/-- Primitive Dirichlet GRH gives the nonvanishing hypothesis for the explicit
formula, including imprimitive characters and all points away from the pole. -/
theorem DirichletGRH.nonvanishing (h : DirichletGRH) :
    ErdosGRH.DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s hs hreg
  have hs₀ : 0 < s.re := (by norm_num : (0 : ℝ) < 1 / 2).trans hs
  let : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hreg' : χ.primitiveCharacter ≠ 1 ∨ s ≠ 1 := by
    refine hreg.imp_left fun hχ h₁ ↦ hχ ?_
    exact χ.changeLevel_primitiveCharacter.symm.trans
      ((changeLevel_eq_one_iff χ.conductor_dvd_level).mpr h₁)
  have heq := LFunction_changeLevel χ.conductor_dvd_level χ.primitiveCharacter hreg'
  rw [χ.changeLevel_primitiveCharacter] at heq
  rw [heq]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun p hp ↦
    GRH.eulerFactor_ne_zero _ (Nat.prime_of_mem_primeFactors hp) hs₀)
  intro hz
  refine hs.ne' (h _ χ.primitiveCharacter χ.primitiveCharacter_isPrimitive s hz ?_)
  rintro ⟨n, hn, rfl⟩
  rw [← Complex.ofReal_intCast, Complex.ofReal_re] at hs₀
  exact hs₀.not_ge (by exact_mod_cast GRH.trivialZeros_nonpos _ hn)

end Chowla
