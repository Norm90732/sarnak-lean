module

public import Chowla.Divisors.Laws
public import Chowla.Divisors.Subsets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

/-- The expected number of size-m subsets of S dividing a random integer. -/
lemma I_factorial (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => ∑ h ∈ S.powersetCard m,
      if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) = b * elementary S m := by
  rw [I_sum u b _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _),
    elementary, mul_sum]
  exact sum_congr rfl fun h hh => Swap.I_dvd u b
    (prod_pos fun p hp => (hS p ((mem_powersetCard.mp hh).1 hp)).pos)

lemma prod_dvd_of_primes {h : Finset ℕ} {n : ℕ}
    (hp : ∀ p ∈ h, p.Prime) (hd : ∀ p ∈ h, p ∣ n) : (∏ p ∈ h, p) ∣ n := by
  rw [← Int.natCast_dvd_natCast, Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp' q hq hn => ((Nat.coprime_primes (hp p hp') (hp q hq)).mpr hn).isCoprime)
    (fun p hp' => Int.natCast_dvd_natCast.mpr (hd p hp'))

lemma bdd_flag (P : ℕ → Prop) [DecidablePred P] :
    Bdd fun _ n => if P n then (1:ℝ) else 0 := by
  refine ⟨1, fun _ _ => ?_⟩
  dsimp only
  split <;> simp

lemma I_rare (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    I u b (fun _ n => if (m:ℝ) ≤ w S n then (1:ℝ) else 0) ≤ b * elementary S m := by
  rw [← I_factorial u b S m hS]
  refine I_mono u b (bdd_flag _) (bdd_sum _ (fun h : Finset ℕ => fun _ n =>
    if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0) (fun h _ => Swap.bdd_dvd _)) ?_
  intro X n
  split
  · rename_i h
    rw [w_eq_card] at h
    have hc : m ≤ #(S.filter fun p : ℕ => (p:ℤ) ∣ n) := by exact_mod_cast h
    obtain ⟨T,hT,hcard⟩ := exists_subset_card_eq hc
    have hm : T ∈ S.powersetCard m := mem_powersetCard.mpr
      ⟨hT.trans (filter_subset _ _), hcard⟩
    have hdvd : (∏ p ∈ T, p) ∣ n :=
      prod_dvd_of_primes (fun p hp => hS p (mem_filter.mp (hT hp)).1)
        (fun p hp => Int.natCast_dvd_natCast.mp (mem_filter.mp (hT hp)).2)
    have he := single_le_sum (s := S.powersetCard m)
      (f := fun h => if (∏ p ∈ h, p) ∣ n then (1:ℝ) else 0)
      (fun _ _ => by split <;> simp) hm
    rw [ite_eq_left hdvd] at he
    exact he
  · exact sum_nonneg fun _ _ => by split <;> simp

/-- The rare-event bound can be used for an arbitrary predicate lying over the tail. -/
lemma I_rare_sub (u : Cut) (b : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ p ∈ S, p.Prime) (P : ℕ → Prop) [DecidablePred P]
    (h : ∀ n, P n → (m:ℝ) ≤ w S n) :
    I u b (fun _ n => if P n then (1:ℝ) else 0) ≤ b * elementary S m := by
  refine (I_mono u b (bdd_flag P) (bdd_flag _) ?_).trans (I_rare u b S m hS)
  intro X n
  by_cases hp : P n
  · simp [hp, h n hp]
  · rw [ite_eq_right hp]
    split <;> simp

/-- On a rare unweighted set, at most U marked rows can contribute
at one common output. The shift may be chosen differently for each row. -/
lemma sum_rare (u : Cut) (b : ℕ) (A S : Finset ℕ) {Q : ℕ}
    (hA : ∀ d ∈ A, 0 < d ∧ d < 2*Q)
    (hS : ∀ p ∈ S, p.Prime) (m : ℕ) (a : ℕ → ℤ)
    (P : ℤ → Prop) [DecidablePred P] {U : ℝ} (hU : 0 ≤ U)
    (hrare : ∀ z, P z → (m:ℝ) ≤ w S z)
    (hcap : ∀ z, P z →
      (∑ d ∈ A, if (d:ℤ) ∣ z - a d then (1:ℝ) else 0) ≤ U) :
    (∑ d ∈ A, I u b (fun _ n => if P ((d:ℤ)*n+a d) then (1:ℝ) else 0))
      ≤ U * ((2*Q*b:ℕ) : ℝ) * elementary S m := by
  let H : ℕ → Obs := fun d _ n =>
    if (d:ℤ) ∣ (n:ℤ)-a d then if P n then 1 else 0 else 0
  have hH (d : ℕ) : Bdd (H d) := by
    refine ⟨1, fun _ _ => ?_⟩
    unfold H
    split_ifs <;> simp
  let F (z : ℤ) := if P z then (1:ℝ) else 0
  have hF (z : ℤ) : |F z| ≤ 1 := by unfold F; split <;> simp
  calc
    _ ≤ ∑ d ∈ A, I u (2*Q*b) (H d) := by
      apply sum_le_sum
      intro d hd
      change I u b (fun _ n => F ((d:ℤ)*n+a d)) ≤ _
      rw [I_progression u b hF (hA d hd).1 (a d)]
      exact I_mono_time u (Nat.mul_le_mul_right _ (hA d hd).2.le) (hH d)
        (fun _ _ => by unfold F; split_ifs <;> simp)
    _ = I u (2*Q*b) (fun X n => ∑ d ∈ A, H d X n) :=
      (I_sum u _ _ _ (fun d _ => hH d)).symm
    _ ≤ I u (2*Q*b) (fun _ n => U * F n) := by
      apply I_mono u _ (bdd_sum _ _ (fun d _ => hH d))
        ((bdd_const U).mul ⟨1, fun _ n => hF n⟩)
      intro X n
      by_cases hp : P n
      · simpa only [H, F, ite_eq_left hp, mul_one] using hcap _ hp
      · simp [H, F, hp]
    _ ≤ _ := by
      rw [I_const_mul u _ _ (show Bdd (fun _ n => F n) from ⟨1, fun _ n => hF n⟩), mul_assoc U]
      exact mul_le_mul_of_nonneg_left (I_rare_sub u (2*Q*b) S m hS (fun n => P n)
        (fun n h => hrare _ h)) hU

end Chowla.Divisors
