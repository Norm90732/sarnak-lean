module

public import Chowla.Sieve.Window
public import Chowla.Law.Band
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # The unmarked ordinary sample at one starting position -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- A fixed multiple of P containing every integer argument of the sample. -/
def span (s : Finset ℕ) : ℕ := 4 + 2 * ∑ i ∈ s, i

lemma span_ge (s : Finset ℕ) : 4 ≤ span s := by unfold span; omega

def shifts (s : Finset ℕ) (i : Fin (s.erase 0).card) : ℕ := ((s.erase 0).equivFin.symm i).val

lemma shifts_mem (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ∈ s.erase 0 := ((s.erase 0).equivFin.symm i).property

lemma shifts_nonzero (s : Finset ℕ) (i : Fin (s.erase 0).card) : shifts s i ≠ 0 :=
  (mem_erase.mp (shifts_mem s i)).1

lemma shifts_bound (s : Finset ℕ) (i : Fin (s.erase 0).card) :
    shifts s i ≤ ∑ h ∈ s, h :=
  single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _)
    (mem_erase.mp (shifts_mem s i)).2

lemma prod_shifts {s : Finset ℕ} (hs : 0 ∈ s) (F : ℕ → ℂ) :
    ∏ h ∈ s, F h = F 0 * ∏ i, F (shifts s i) := by
  rw [← mul_prod_erase _ _ hs]
  congr 1
  exact (prod_coe_sort (s.erase 0) F).symm.trans
    ((Equiv.prod_comp (s.erase 0).equivFin.symm (fun i => F i.val)).symm)

lemma fits_arguments {P N : ℕ} {s : Finset ℕ} (hP : 0 < P) (hN : span s * P < N) :
    (∀ p ∈ primes P, p.Prime ∧ P ≤ p ∧ p < N) ∧
    (∀ i, (shifts s i : ZMod N) ≠ 0) ∧
    (∀ p ∈ primes P, ∀ v ∈ range P, ∀ i, v + p * shifts s i < N) := by
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  unfold span at hN
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := mem_primes.mp hp
    exact ⟨h₃, h₁, by omega⟩
  · intro i
    have hl := shifts_bound s i
    have hm := Nat.le_mul_of_pos_right (∑ h ∈ s, h) hP
    have hu : shifts s i < N := by nlinarith
    intro he
    exact shifts_nonzero s i ((ZMod.val_natCast_of_lt hu).symm.trans (by rw [he]; simp))
  · intro p hp v hv i
    have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le (shifts_bound s i)
    have := mem_range.mp hv
    nlinarith

/-- Intrinsic Gowers norm on the actual length-P starting word. -/
def wordNorm (j P : ℕ) (C : Obs) (X n : ℕ) : ℝ :=
  finiteSupportGowersNorm j (Ico 0 (P : ℤ)) (fun v => (C X (n+v.toNat) : ℂ))

private lemma lift_mean {ι : Type*} (T : Finset ι) (f : ι → ℝ) :
    (((𝔼 i ∈ T, f i) : ℝ) : ℂ) = 𝔼 i ∈ T, (f i : ℂ) := by
  simp [expect_eq_sum_div_card]

lemma unmarked_eq {s : Finset ℕ} (hs : 0 ∈ s) (P : ℕ) (C : Obs) (X n : ℕ) :
    (unmarked P s C X n : ℂ) =
      𝔼 p ∈ primes P, (factor P p X n : ℂ) * (𝔼 v ∈ range P, (C X (n+v) : ℂ) *
        ∏ i, (C X (n+(v+p*shifts s i)) : ℂ)) := by
  unfold unmarked
  rw [lift_mean]
  refine expect_congr rfl fun p _ => ?_
  rw [lift_mean, mul_expect]
  refine expect_congr rfl fun v _ => ?_
  rw [Complex.ofReal_mul, step, Complex.ofReal_prod, prod_shifts hs]
  simp [add_assoc]

theorem unmarked_field {s : Finset ℕ} (hs : 0 ∈ s) {P R N j : ℕ} [Fact N.Prime]
    (hj : s.card ≤ j) (hR : 0 < R) (hP : threshold j R ≤ P) (hN : span s * P < N)
    {C : Obs} (hC : UnitBound C) (X n : ℕ) :
    Real.log P * ((primes P).card / (N : ℝ)) *
        ((P / (N : ℝ)) * |unmarked P s C X n|)^2 ≤
      loss j R * (wordNorm j P C X n +
        gowersNorm j (fluctuation j R P 0 N (N := N))) := by
  have hP' := (Nat.zero_lt_one.trans (threshold_gt j hR)).trans_le hP
  have h4 : 4 * P < N := lt_of_le_of_lt (Nat.mul_le_mul_right _ (span_ge s)) hN
  obtain ⟨hS,hne,harg⟩ := fits_arguments hP' hN
  let f (v : ℕ) : ℂ := C X (n+v)
  have hf (v) : ‖f v‖ ≤ 1 := by
    rw [show f v = (C X (n+v) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs]
    exact hC _ _
  have ha (p) (hp : p ∈ primes P) : ‖(factor P p X n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact unit_factor hp X n
  have hk : (s.erase 0).card + 1 ≤ j := (card_erase_add_one hs).le.trans hj
  have hz := integer_sample hk hR hP (fits_starts h4) (primes P) hS
    (fun p => (factor P p X n : ℂ)) ha (shifts s) hne harg f (fun _ => f) hf (fun _ => hf)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, unmarked_eq hs]
  exact hz

end Chowla.Sieve
