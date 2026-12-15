module

public import Chowla.Divisors.Choice
public import Chowla.Divisors.Period
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {A : Finset ℕ} {Q : ℕ} {U V ε : ℝ}

lemma center_le_joint (u : Cut) (b : ℕ) (A : Finset ℕ) (U V : ℝ) (P : ℕ → ℤ → Prop)
    [∀ d, DecidablePred (P d)] :
    losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
    losses u b A (fun d z => (U ≤ w A z ∧ w A z ≤ V) ∧ P d z) := by
  apply sum_le_sum
  intro d hd
  apply I_mono u b (bdd_fail _) (bdd_fail _)
  intro X n
  split_ifs <;> grind

lemma center_loss (u : Cut) (b : ℕ) (hQ : 0 < Q)
    (hA : ∀ d ∈ A, Q ≤ d ∧ d < 2*Q) (hμ : 0 < mass A)
    (h : losses u b A (fun _ z => U ≤ w A z ∧ w A z ≤ V) ≤
      ε * b * Q * mass A) :
    I u b (fun _ n => w A n / mass A - W A U V n) ≤ ε * b := by
  let F (z : ℤ) := if U ≤ w A z ∧ w A z ≤ V then (0:ℝ) else 1
  have hf (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  let G (d : ℕ) : Obs := fun _ n => if d ∣ n then F n else 0
  have hg (d : ℕ) : Bdd (G d) := by
    refine ⟨1,fun X n => ?_⟩
    unfold G
    split
    · exact hf _
    · simp
  have hp (d : ℕ) (hd : d ∈ A) :
      (Q:ℝ) * I u b (G d) ≤ I u b (fun _ n => F ((d:ℤ)*n)) := by
    have hd' := hQ.trans_le (hA d hd).1

    have e := I_progression u b hf hd' 0
    simp only [add_zero,sub_zero,Int.natCast_dvd_natCast] at e
    rw [e]
    change _ ≤ I u (d*b) (G d)
    apply le_trans _ (I_mono_time u (Nat.mul_le_mul_right b (hA d hd).1)
      (hg d) (fun X n => by unfold G F; split_ifs <;> simp))
    apply le_of_eq
    symm
    apply I_period_scale u b Q (Nat.factorial_pos (2*Q))
      (fun n => if d ∣ n then F n else 0) (hg d)
    intro x
    have he : x+(2*Q).factorial ≡ x [MOD (2*Q).factorial] := by
      show (x+(2*Q).factorial) % (2*Q).factorial = x % (2*Q).factorial
      rw [Nat.add_mod_right]
    simp only [he.dvd_iff (Nat.dvd_factorial hd' (hA d hd).2.le),F,w_modEq hQ hA he]
  have hall := (sum_le_sum hp).trans h
  rw [← mul_sum, ← I_sum u b _ G (fun d _ => hg d)] at hall
  have hsum (X n : ℕ) : (∑ d ∈ A, G d X n) =
      (w A n / mass A - W A U V n) * mass A := by
    have he : (∑ d ∈ A, G d X n) = w A n * F n := by
      rw [w_nat,sum_mul]
      apply sum_congr rfl
      intro d hd
      unfold G
      split <;> simp
    rw [he]
    unfold F W
    split
    · simp
    · rw [sub_zero,mul_one,div_mul_cancel₀ _ hμ.ne']
  simp only [hsum] at hall
  have hb : Bdd (fun _ n => w A n / mass A - W A U V n) := by
    refine ⟨A.card / mass A,fun X n => ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (W_le ..))]
    exact (sub_le_self _ (W_nonneg ..)).trans (div_le_div_of_nonneg_right (w_le_card ..) hμ.le)
  rw [I_mul_const u b hb,← mul_assoc] at hall
  have h' := le_of_mul_le_mul_right hall hμ
  rw [mul_comm (ε * b)] at h'
  exact le_of_mul_le_mul_left h' (Nat.cast_pos.mpr hQ)

end Chowla.Divisors
