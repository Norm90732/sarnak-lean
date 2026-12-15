module

public import Chowla.MarkedArithmetic.Translate
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N Y Z : ℝ} {S T : Finset ℕ}

theorem Data.windows (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C (Fintype.card ι) K M D n k p B P U H N L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p B L hF a f hf
  have hs (j : ℕ) (hj : j ∈ range n) := hf (a+j)
    (mem_Ico.mpr ⟨by omega, Nat.add_lt_add_left (mem_range.mp hj) _⟩)
  unfold AllowedOn at hs
  choose! g hg he using hs
  have hsum := hdet hF a g hg
  rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
  calc
    _ = (M:ℝ) * ∑ j ∈ range n, corr M (v A (a+j)) (g j) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← Int.natCast_add]
      exact (corr_eq _ _ _ _ _ (he j hj)).symm
    _ ≤ M * (5*n*exp (-p/16)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

theorem BandBounds.window_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p B L : ℝ},
      Feasible d C j K M D n k p B P 2 H (2*Y) L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  simpa only [Fintype.card_fin,ρ_repeat] using! (h.repeat j).windows d hd c

theorem BandBounds.window_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {K M D n k : ℕ} [NeZero M] [NeZero D] {p L : ℝ},
      Feasible 1 C (j+1) K M D n k p 0 P 2 H (2*Z) L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n),
        |∑ i ∈ range M, (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := (h.pair hT hyz j 1).windows 1 le_rfl 1
  refine ⟨C,hC,?_⟩
  intro K M D n k _ _ p L hF a
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hdet
  have hh := hdet hF a (fun _ _ => 1) (fun x _ => allowed_one M hF.sizes.p_pos.le x)
  simpa only [ρ_joint h.prime hT.prime hd,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs] using! hh

end Chowla.MarkedArithmetic
