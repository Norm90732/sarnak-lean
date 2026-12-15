module

public import Chowla.Divisors.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

variable {S T A : Finset ℕ} {D d m : ℕ}

lemma I_affine_mean (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => w S ((d:ℤ)*n+a)) = b * mass S := by
  rw [I_affine_eq u b S hp hd (fun x => x) S.card (fun z => by
    rw [abs_of_nonneg (w_nonneg _ _)]; exact w_le_card _ _) a]
  exact I_w u b S fun p h => (hp _ h).pos

lemma bdd_sq_w (S : Finset ℕ) (z : ℕ → ℤ) :
    Bdd (fun _ n => (w S (z n)-mass S)^2) := by
  simp only [sq]
  exact ((bdd_w S z).sub (bdd_const _)).mul ((bdd_w S z).sub (bdd_const _))

lemma I_affine_variance (u : Cut) (b : ℕ) {S : Finset ℕ} {d : ℕ}
    (hp : ∀ p ∈ S, p.Prime) (hd : ∀ p ∈ S, ¬ p ∣ d) (a : ℤ) :
    I u b (fun _ n => (w S ((d:ℤ)*n+a)-mass S)^2) ≤ b * mass S := by
  have hv (z : ℤ) : |(w S z-mass S)^2| ≤ ((S.card:ℝ)+mass S)^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (w_nonneg _ _),abs_of_nonneg (mass_nonneg _)]
    exact add_le_add (w_le_card _ _) le_rfl
  rw [I_affine_eq u b S hp hd (fun x => (x-mass S)^2) _ hv a]
  simp only [w_nat,mass]
  exact Swap.I_prime_variance_le u b S hp

lemma forced_count {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) (n : ℕ) :
    w S ((d:ℤ)*n+a) = ((hits S d).card:ℝ) + w (S \ hits S d) ((d:ℤ)*n+a) := by
  unfold w
  rw [← sum_sdiff (hits_sub S d), add_comm]
  congr 1
  calc
    _ = ∑ _p ∈ hits S d, (1:ℝ) := by
      apply sum_congr rfl
      intro p hp
      exact ite_eq_left (dvd_add (dvd_mul_of_dvd_left (mem_hits.mp hp).2 _) (ha p hp))
    _ = _ := by simp

lemma mass_sdiff_le (S : Finset ℕ) (d : ℕ) : mass (S \ hits S d) ≤ mass S :=
  sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

lemma Separated.mass_sdiff_ge (hs : Separated D m S T) (ht : Tagged D m S T d)
    (hm : 0 < m) : mass S - 1 ≤ mass (S \ hits S d) := by
  have he : mass (hits S d) ≤ 1 := by
    calc
      _ ≤ ∑ _p ∈ hits S d, (m:ℝ)⁻¹ := by
        apply sum_le_sum
        intro p hp
        exact inv_anti₀ (by positivity : (0:ℝ) < m)
          (by exact_mod_cast (hs.small p (hits_sub _ _ hp)).2.2.2)
      _ = 1 := by
        rw [sum_const, nsmul_eq_mul, (hs.hits_card ht).1]
        exact mul_inv_cancel₀ (by positivity)
  have he' : mass (S \ hits S d) + mass (hits S d) = mass S :=
    sum_sdiff (hits_sub _ _)
  linarith

lemma off_hits {p : ℕ} (h : p ∈ S \ hits S d) : ¬ p ∣ d :=
  fun hd => (mem_sdiff.mp h).2 (mem_hits_nat.mpr ⟨(mem_sdiff.mp h).1,hd⟩)

lemma Separated.I_intervalBad (u : Cut) (b : ℕ)
    (hs : Separated D m S T) (ht : Tagged D m S T d) (hm : 0 < m)
    {j l : ℕ} {t : ℝ} (ht0 : 0 < t)
    (hj : (j:ℝ)+1+t ≤ mass S) (hl : mass S+t ≤ l)
    {a : ℤ} (ha : ∀ p ∈ hits S d, (p:ℤ) ∣ a) :
    I u b (fun _ n => if ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧
      w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ) then (0:ℝ) else 1) ≤
      (b:ℝ) * mass S / t^2 := by
  let P (n : ℕ) := ((m+j:ℕ):ℝ) ≤ w S ((d:ℤ)*n+a) ∧ w S ((d:ℤ)*n+a) ≤ ((m+l:ℕ):ℝ)
  have hP : Bdd fun _ n => if P n then (0:ℝ) else 1 := by
    refine ⟨1, fun _ _ => ?_⟩
    dsimp only
    split <;> simp
  have h₁ := hs.mass_sdiff_ge ht hm
  have h₂ := mass_sdiff_le S d
  rw [le_div_iff₀ (by positivity), ← I_mul_const u b hP]
  refine (I_mono u b (hP.mul (bdd_const _)) (bdd_sq_w (S \ hits S d)
    (fun n => (d:ℤ)*n+a)) ?_).trans ((I_affine_variance u b
    (fun p hp => (hs.small p (mem_sdiff.mp hp).1).1) (fun p hp => off_hits hp) a).trans
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  intro X n
  split
  · rw [zero_mul]; exact sq_nonneg _
  · rename_i hf
    rw [one_mul, ← sq_abs (w _ _ - _)]
    apply pow_le_pow_left₀ ht0.le
    unfold P at hf
    rw [forced_count ha n,(hs.hits_card ht).1,Nat.cast_add,Nat.cast_add] at hf
    by_cases hlo : (j:ℝ) ≤ w (S \ hits S d) ((d:ℤ)*n+a)
    · have hu : (l:ℝ) < w (S \ hits S d) ((d:ℤ)*n+a) := by
        by_contra! hh
        exact hf ⟨by linarith,by linarith⟩
      exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)

end Chowla.Divisors
