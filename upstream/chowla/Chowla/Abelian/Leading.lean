module

public import Chowla.Abelian.Residues
public import Chowla.Abelian.Test
public import Chowla.Lift.Basic
public import OAI.Combinatorics.Progressions.Polynomial.SchmidtShortDualVector

/-! # Inverse Weyl for the leading term against a periodic weight

Choosing one residue leaves an unweighted progression. Its step raises
the denominator by at most a fixed power of the original period.
-/

@[expose] public section
noncomputable section
open Finset Polynomial OAI.Erdos3

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k d : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

def phaseSum (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) :=
  ∑ n ∈ range N, ψ n * ePhase (P.eval n)

/-- Only the inverse bias and the period enter the power saving. -/
structure Bias (P : ℝ[X]) (ψ : ℕ → ℂ) (N : ℕ) (B : ℝ) : Prop where
  unit : ∀ n, ‖ψ n‖ ≤ 1
  period : ∃ d : ℕ, 0 < d ∧ (d:ℝ) ≤ B ∧ Function.Periodic ψ d
  large : (N:ℝ) ≤ B * ‖phaseSum P ψ N‖

lemma phaseSum_le (h : ∀ n, ‖ψ n‖ ≤ 1) (P : ℝ[X]) (N : ℕ) : ‖phaseSum P ψ N‖ ≤ N :=
  norm_unit_sum (f := fun n => ψ n * ePhase (P.eval n))
    (fun i => by rw [norm_mul,norm_ePhase,mul_one]; exact h i) N

lemma progression_sum (P : ℝ[X]) (a d L : ℕ) :
    polynomialExponentialSum (P.comp (C (d:ℝ) * X + C (a:ℝ))) L =
      ∑ j ∈ range L, ePhase (P.eval (↑(a+d*j:ℕ))) := by
  unfold polynomialExponentialSum
  symm
  refine sum_bij (fun n _ => (n:ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    have := mem_range.mp hn
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  · intro _ _ _ _ he
    omega
  · intro n hn
    obtain ⟨hl,hh⟩ := mem_Ico.mp hn
    exact ⟨n.toNat,mem_range.mpr (by omega),Int.toNat_of_nonneg hl⟩
  · intro n _
    simp only [eval_comp,eval_add,eval_mul,eval_C,eval_X,Int.cast_natCast,Nat.cast_add,
      Nat.cast_mul,add_comm (a:ℝ),ePhase]

lemma constant_le_pow (hB : 2 ≤ B) (C : ℕ) : (C:ℝ) ≤ B^C :=
  (show (C:ℝ) ≤ 2^C by exact_mod_cast (@Nat.lt_two_pow_self C).le).trans
    (pow_le_pow_left₀ (by norm_num) hB C)

private lemma lead_plain (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ (B : ℝ) (L : ℕ) (P : ℝ[X]), 2 ≤ B → B^A ≤ L →
      P.natDegree ≤ k+1 → (L:ℝ) ≤ B^2 * ‖polynomialExponentialSum P L‖ →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(L:ℝ)^(k+1)) := by
  obtain ⟨C,r,hC,hr,hw⟩ := polynomial_weyl_inverse_power_bound k
  refine ⟨C+2*r,by omega,?_⟩
  intro B L P hB hL hp hs
  have hb : 0 < B := by linarith
  have hδ : 0 < (B^2)⁻¹ := by positivity
  have hδ₁ : (B^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hl : 0 < L := Nat.cast_pos.mp ((by positivity : 0 < B^(C+2*r)).trans_le hL)
  have hm : (C:ℝ) / ((B^2)⁻¹)^r ≤ B^(C+2*r) := by
    rw [inv_pow,div_inv_eq_mul,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_right (constant_le_pow hB C) (by positivity)
  have h₁ : (C:ℝ) ≤ ((B^2)⁻¹)^r * L := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hm.trans hL)
  have h₂ : (B^2)⁻¹ * L ≤ ‖polynomialExponentialSum P L‖ := by
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀' (by positivity)).mpr hs
  obtain ⟨q,hq,hq',a,ha⟩ := hw P L _ hp hl hδ hδ₁ h₁ h₂
  refine ⟨q,hq,hq'.trans hm,a,ha.trans ?_⟩
  rw [← div_div]
  exact div_le_div_of_nonneg_right hm (by positivity)

lemma leading (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k+1 → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ Near ((q:ℝ) * P.coeff (k+1)) (B^A/(N:ℝ)^(k+1)) := by
  obtain ⟨A,hA,hw⟩ := lead_plain k
  refine ⟨A+2*(k+1),by omega,?_⟩
  intro B N P ψ hB hN hp hs
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  obtain ⟨d,hd,hdB,hper⟩ := hs.period
  obtain ⟨a,_,L,_,hL,hg⟩ := large_class hd hdB hper hs.unit
    (fun n => (norm_ePhase (P.eval n)).le) hs.large
  have hm : B^A ≤ L := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B^2)
    rw [← pow_add]
    exact (pow_le_pow_right₀ hb' (by omega : 2+A ≤ A+2*(k+1))).trans (hN.trans hL)
  rw [← progression_sum] at hg
  obtain ⟨q,hq,hqB,v,hv⟩ := hw B L _ hB hm (degree_affine hp _ _) hg
  rw [affine_comp_top_coeff P hp _ _ (by positivity)] at hv
  refine ⟨q*d^(k+1),by positivity,?_,v,?_⟩
  · rw [Nat.cast_mul,Nat.cast_pow,pow_add B A (2*(k+1))]
    exact mul_le_mul hqB ((pow_le_pow_left₀ (Nat.cast_nonneg _) hdB _).trans
      (pow_le_pow_right₀ hb' (by omega))) (by positivity) (by positivity)
  · rw [Nat.cast_mul,Nat.cast_pow,mul_right_comm, mul_assoc]
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^(A+2*(k+1))).trans_le hN
    have hl : 0 < (L:ℝ) := (by positivity : 0 < B^A).trans_le hm
    refine hv.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ B^A * (B^2*L)^(k+1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn.le hL _) (by positivity)
      _ = _ := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add]

end Chowla.Abelian

