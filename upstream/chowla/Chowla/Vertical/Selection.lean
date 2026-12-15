module

public import Chowla.Vertical.WeightedTorus
public import Chowla.Terminal.Native
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Selecting a common component of native interval tests -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier Real
open scoped NNReal BigOperators TensorProduct
namespace Chowla.Vertical
open Terminal Levels MarkedGraph Direct

attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {u : ℕ}
  {p q T U M : ℝ} {f : Word} {J : Type*} [Fintype J]

theorem mass_bound (D : Scene) (u : ℕ) :
    (∑ n ∈ Ico u (u+D.h), ‖(Band.F D.S (Band.mark D.U) D.j n : ℂ)‖) ≤ D.massAt u := by
  apply sum_le_sum
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs, Band.F, mul_assoc, mul_comm (Band.mark D.U n),
    abs_mul, ← weight, abs_of_nonneg (weight_nonneg D.S D.U D.j n)]
  exact mul_le_of_le_one_left (weight_nonneg ..) (Law.abs_L n)

theorem large_component (hd : 0 < D.h) (ht : 1 ≤ T) (hm : 0 < M)
    (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2 * T * M ≤ U)
    (hl : D.Large T u f) (g : J → Word)
    (he : ∀ n, ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2)
    (hs : ∀ j, Supported u D.h (g j)) (hb : ∀ j, UnitTest (g j)) :
    ∃ j, D.Large U u (g j) := by
  have ht' := zero_lt_one.trans_le ht
  have hδ : 0 < 1/(2*T) := by positivity
  have hB : 0 < 2*(D.h:ℝ) := by positivity
  have heq : 1/(2*T) * (2*D.h) = (D.h:ℝ)/T := by field_simp
  have h₁ : 1/(2*T) * (2*D.h) ≤ D.sizeAt u f := by
    rw [heq, div_le_iff₀ ht',mul_comm]
    exact hl.corr
  obtain ⟨j,hj'⟩ := weighted_component (Ico u (u+D.h))
    (fun n => (Band.F D.S (Band.mark D.U) D.j n : ℂ)) f g hδ hB hm hj
      ((mass_bound D u).trans hl.mass) (fun n _ => he n) h₁
  refine ⟨j,hs j,hb j,hl.mass,?_⟩
  rw [heq, div_div, div_le_iff₀ (by positivity), mul_comm, show T * (2*M) = 2*T*M by ring] at hj'
  exact hj'.trans (mul_le_mul_of_nonneg_right hu (Scene.size_nonneg D u (g j)))

/-- Keep all cutoffs and periodic multipliers unchanged. The only
pigeonhole step is over the common list of frequencies. -/
theorem many_component (hd : 0 < D.h) (hy : 0 < D.Y)
    (h : D.Many T (NativeTest G D.h p)) (hTU : T ≤ U) (hpq : p ≤ q)
    (hm : 0 < M) (hj : (Fintype.card J:ℝ) ≤ M) (hu : 2*T*M ≤ U)
    (P : J → Nil G → Prop)
    (hv : ∀ t : Nil G, t.ComplexityLE p → t.normBound ≤ 1 →
      ∃ V : J → Nil G, (∀ j, (V j).ComplexityLE q ∧ (V j).normBound ≤ 1 ∧ P j (V j)) ∧
        ∀ x, ‖(∑ j, (V j).eval x) - t.eval x‖ ≤ 1/(2*T)/2) :
    ∃ j : J, D.Many U (fun u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t) := by
  classical
  have hT := zero_lt_one.trans_le h.one
  have hA : T * (univ : Finset J).card ≤ U := by
    rw [card_univ]
    exact (mul_le_mul_of_nonneg_left hj hT.le).trans
      ((by nlinarith only [mul_pos hT hm] : T*M ≤ 2*T*M).trans hu)
  have hm' := h.partition (F:=fun j u f => ∃ t : Nil G, Native G D.h q u f t ∧ P j t)
    hy hTU hA
  suffices H : ∀ u, D.X ≤ u → u < 2*D.X → ∀ f, D.Large T u f → NativeTest G D.h p u f →
      ∃ j ∈ (univ:Finset J), ∃ g, (∃ t : Nil G, Native G D.h q u g t ∧ P j t) ∧
        D.Large U u g by
    obtain ⟨j,_,h'⟩ := hm' H
    exact ⟨j,h'⟩
  rintro u _ _ f hl ⟨t,ht⟩
  obtain ⟨V,hV,herr⟩ := hv t ht.complexity ht.norm
  obtain ⟨a,b,m,ha,hab,hb,hm₀,hmp,ψ,hψ,hψ',hf⟩ := ht.data
  let g (j : J) (n : ℕ) : ℂ := if n ∈ Ico a b then ψ n * (V j).eval (fun _ => n) else 0
  have hnorm (j : J) (n : ℕ) : ‖ψ n * (V j).eval (fun _ => n)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (((V j).norm_eval_le _).trans
      (by simpa using NNReal.coe_le_coe.mpr (hV j).2.1))
  have hs (j : J) : Supported u D.h (g j) := by
    intro n hn
    have h₁ : n ∈ Ico a b := by by_contra h₁; exact hn (ite_eq_right h₁)
    exact ⟨ha.trans (mem_Ico.mp h₁).1,(mem_Ico.mp h₁).2.trans_le hb⟩
  have hunit (j : J) : UnitTest (g j) := by
    intro n
    simp only [g]
    split
    · exact hnorm _ _
    · simp
  have he (n : ℕ) : ‖(∑ j, g j n) - f n‖ ≤ 1/(2*T)/2 := by
    by_cases hn : n ∈ Ico a b
    · simp only [g,hf n,ite_eq_left hn,← mul_sum, ← mul_sub, norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' n)).trans (herr _)
    · simp only [g,hf n,ite_eq_right hn, sum_const_zero, sub_zero, norm_zero]
      positivity
  obtain ⟨j,hj'⟩ := large_component hd h.one hm hj hu hl g he hs hunit
  exact ⟨j,mem_univ _,g j,⟨V j,⟨(hV j).1,(hV j).2.1,a,b,m,ha,hab,hb,hm₀,
    hmp.trans (exp_le_exp.mpr hpq),ψ,hψ,hψ',fun _ => rfl⟩,(hV j).2.2⟩,hj'⟩

end Chowla.Vertical
