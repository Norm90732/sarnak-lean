module

public import Chowla.Sieve.Sample
public import Chowla.LinearForms.Integer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A prime-weighted sample on an integer window

Starting positions are normalized on range P and the comparison word
uses the intrinsic integer cube norm on [0,P). The other arguments are
nonnegative and only need to be smaller than the field characteristic.
-/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 Chowla.LinearForms
open scoped BigOperators

namespace Chowla.Sieve
variable {N P s R k : ℕ}

def starts (P : ℕ) : Finset ℤ := Ico 0 (P : ℤ)

def startWord (N P : ℕ) (f : ℕ → ℂ) : ZMod N → ℂ :=
  imageExtension (Int.castAddHom (ZMod N)) (starts P) (fun x => f x.toNat)

lemma fits_starts (hN : 4 * P < N) : Fits N (starts P) := by
  refine fits_of_small fun x hx => ?_
  obtain ⟨hl, hr⟩ := mem_Ico.mp hx
  rw [abs_of_nonneg hl]
  omega

lemma startWord_bound [NeZero N] (hT : Fits N (starts P))
    (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (z : ZMod N) :
    ‖startWord N P f z‖ ≤ 1 := by
  unfold startWord
  rw [← hT.restrict_lift, restrictTo]
  split
  · exact hf _
  · simp

lemma startWord_mean [NeZero N] (f : ℕ → ℂ) (g : ZMod N → ℂ) :
    (𝔼 z, startWord N P f z * g z) = ((P : ℂ) / N) *
      (𝔼 v ∈ range P, f v * g v) := by
  have he : (∑ z, startWord N P f z * g z) =
      ∑ x ∈ starts P, f x.toNat * g (x : ZMod N) := by
    simp only [startWord, imageExtension, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_eq_single_of_mem (x : ZMod N) (mem_univ _)]
    · simp [Int.coe_castAddHom]
    · intro y _ hy
      simp [Int.coe_castAddHom, Ne.symm hy]
  have he' : (∑ x ∈ starts P, f x.toNat * g (x : ZMod N)) =
      ∑ v ∈ range P, f v * g v := by
    refine sum_bij (fun x _ => x.toNat) ?_ ?_ ?_ ?_
    · intro x hx
      obtain ⟨_, h⟩ := mem_Ico.mp hx
      rw [mem_range]
      omega
    · intro x hx y hy heq
      have := (mem_Ico.mp hx).1
      have := (mem_Ico.mp hy).1
      omega
    · intro v hv
      rw [mem_range] at hv
      exact ⟨(v : ℤ), mem_Ico.mpr ⟨by omega, by omega⟩, by simp⟩
    · intro x hx
      have hl := (mem_Ico.mp hx).1
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hl]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, he, he', ← card_mul_expect, card_range]
  ring

variable [Fact N.Prime]

/-- The raw comparison retains the exact two normalizing densities. -/
theorem integer_sample_window {M : ℕ} (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts M))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range M, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((M / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts M) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) := by
  let H : Fin (k+1) → ZMod N := Fin.cons 0 fun i => (h i : ZMod N)
  let F : Fin (k+1) → ZMod N → ℂ := Fin.cons (startWord N M f)
    (fun i z => g i z.val)
  have hH (i : Fin k) : H 0 ≠ H i.succ := by
    simpa only [H, Fin.cons_zero, Fin.cons_succ] using (hn i).symm
  have hF (i : Fin (k+1)) (x : ZMod N) : ‖F i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero => exact startWord_bound hT f hf x
    | succ i => exact hg i x.val
  have he (p : ℕ) (hp : p ∈ S) :
      progression H F p = (M / (N : ℂ)) * (𝔼 v ∈ range M, f v * ∏ i, g i (v + p * h i)) := by
    unfold progression
    simp only [Fin.prod_univ_succ, H, F, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
    rw [startWord_mean f (fun z : ZMod N => ∏ i, g i (z + h i * (p : ZMod N)).val)]
    congr 1
    refine expect_congr rfl fun v hv => ?_
    congr 1
    refine prod_congr rfl fun i _ => ?_
    rw [mul_comm (h i : ZMod N), ← Nat.cast_mul, ← Nat.cast_add,
      ZMod.val_natCast_of_lt (hsup p hp v hv i)]
  have hx : (𝔼 p ∈ S, a p * progression H F p) =
      (M / (N : ℂ)) * (𝔼 p ∈ S, a p * (𝔼 v ∈ range M,
        f v * ∏ i, g i (v + p * h i))) := by
    rw [mul_expect]
    exact expect_congr rfl fun p hp => by rw [he p hp, mul_left_comm]
  have hb := prime_progression hks hR hP S hS a ha H F hH hF
  rw [hx, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (hT.gowersNorm_le (Nat.succ_pos k |>.trans_le hks) (fun x => f x.toNat)) _)
    (loss_pos _ hR).le)

/-- Specialization when the window length coincides with the lower prime scale. -/
theorem integer_sample (hks : k+1 ≤ s) (hR : 0 < R) (hP : threshold s R ≤ P)
    (hT : Fits N (starts P))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ P ≤ p ∧ p < N)
    (a : ℕ → ℂ) (ha : ∀ p ∈ S, ‖a p‖ ≤ 1)
    (h : Fin k → ℕ) (hn : ∀ i, (h i : ZMod N) ≠ 0)
    (hsup : ∀ p ∈ S, ∀ v ∈ range P, ∀ i, v + p * h i < N)
    (f : ℕ → ℂ) (g : Fin k → ℕ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    Real.log P * (S.card / (N : ℝ)) *
      ((P / (N : ℝ)) * ‖𝔼 p ∈ S, a p * (𝔼 v ∈ range P,
        f v * ∏ i, g i (v + p * h i))‖)^2 ≤
    loss s R * (finiteSupportGowersNorm s (starts P) (fun x => f x.toNat) +
      gowersNorm s (fluctuation s R P 0 N (N := N))) :=
  integer_sample_window hks hR hP hT S hS a ha h hn hsup f g hf hg

end Chowla.Sieve
