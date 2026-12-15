module

public import Chowla.MarkedArithmetic.Direct
public import Chowla.MarkedArithmetic.Bands
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3 Real Chowla.Levels
open scoped BigOperators

def AllowedOn (d c M : ℕ) (p B : ℝ) (x : ℕ) (f : ℕ → ℂ) : Prop :=
  ∃ g, Allowed d c M p B g ∧ ∀ i ∈ range M, g i = star (f (x+i))

lemma allowed_zero (d c M : ℕ) {p B : ℝ} (_hp : 0 ≤ p) (_hB : 0 ≤ B) (x : ℕ) :
    AllowedOn d c M p B x (fun _ => 0) := by
  refine ⟨fun _ => 0,⟨fun _ => 0,?_,fun _ => by simp,1,inferInstance,fun _ => 0,
    fun _ => by simp, ?_,0,0,le_rfl,Nat.zero_le _,?_⟩,fun _ _ => by simp⟩
  · intro N _ f hf hl
    simp [finiteCorrelation] at hl
    exact ((exp_pos _).not_ge hl).elim
  · simp
    positivity
  · simp

lemma allowed_one (M : ℕ) {p : ℝ} (_hp : 0 ≤ p) (x : ℕ) :
    AllowedOn 1 1 M p 0 x (fun _ => 1) := by
  refine ⟨finiteIndicator (Ico 0 (M:ℤ)),⟨fun _ => 1,?_,fun _ => by simp,1,inferInstance,
    fun _ => 1,fun _ => by simp,?_,0,M,Nat.zero_le _,le_rfl,?_⟩,?_⟩
  · intro N _ f hf hl
    have hh : exp (-((p+8+(↑(1:ℕ):ℝ))^1)) ≤ exp (-(p+8)) := by
      rw [exp_le_exp,pow_one,Nat.cast_one]
      linarith
    simp only [finiteCorrelation,star_one,mul_one] at hl
    exact hh.trans (hl.trans (norm_expect_le_gowersNorm _ _))
  · simp
  · simp
  · intro i hi
    have hi' : (i:ℤ) ∈ Ico 0 (M:ℤ) :=
      mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
    simp [finiteIndicator,hi']

lemma sum_Ico_nat (M : ℕ) (w : ℤ → ℂ) :
    (∑ x ∈ Ico 0 (M:ℤ), w x) = ∑ i ∈ range M, w i := by
  symm
  apply sum_bij (fun (i : ℕ) _ => (i:ℤ))
  · intro i hi
    exact mem_Ico.mpr ⟨by omega,by exact_mod_cast mem_range.mp hi⟩
  · intro i _ j _ e
    exact_mod_cast e
  · intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_Ico.mp hx
    exact ⟨x.toNat,mem_range.mpr (by omega),by omega⟩
  · exact fun _ _ => rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

lemma corr_eq (A : ι → Finset ℕ) (x M : ℕ) (f : ℕ → ℂ) (g : ℤ → ℂ)
    (he : ∀ i ∈ range M, g i = star (f (x+i))) :
    (M:ℝ)*corr M (v A x) g =
      ‖∑ i ∈ range M, ((ρ A (↑(x+i):ℤ)-1:ℝ):ℂ)*f (x+i)‖ := by
  have hsize : #(Ico 0 (M:ℤ)) = M := by simp
  unfold corr finiteCorrelation
  rw [← show ‖(M:ℂ)‖ = M by simp,← norm_mul,
    ← show (↑(#(Ico 0 (M:ℤ))):ℂ) = M by rw [hsize], card_mul_expect,sum_Ico_nat]
  apply congrArg norm
  apply sum_congr rfl
  intro i hi
  simp only [he i hi,star_star,v,centered,Nat.cast_add]

end Chowla.MarkedArithmetic
