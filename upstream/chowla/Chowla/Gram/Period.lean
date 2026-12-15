module

public import Chowla.Erase.Ordinary
public import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Arithmetic of a complete period

Separate an arbitrary second period from a prime band, so that all
other residues can be held fixed while applying a maximal inequality.
-/

@[expose] public section
noncomputable section
open Finset Function

namespace Chowla.Gram
open Erase

variable {p q : ℕ} {f g : ℕ → ℝ}

lemma pm_nonneg (hf : ∀ i, 0 ≤ f i) : 0 ≤ periodMean q f :=
  div_nonneg (sum_nonneg fun i _ => hf i) (Nat.cast_nonneg _)

lemma pm_mono (h : ∀ i, f i ≤ g i) : periodMean q f ≤ periodMean q g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

lemma pm_add (q : ℕ) (f g : ℕ → ℝ) :
    periodMean q (fun i => f i + g i) = periodMean q f + periodMean q g := by
  simp only [periodMean,sum_add_distrib,add_div]

lemma pm_mul (q : ℕ) (x : ℝ) (f : ℕ → ℝ) :
    periodMean q (fun i => x * f i) = x * periodMean q f := by
  simp only [periodMean,← mul_sum,mul_div_assoc]

lemma pm_mul' (q : ℕ) (f : ℕ → ℝ) (x : ℝ) :
    periodMean q (fun i => f i * x) = periodMean q f * x := by
  simp only [periodMean,← sum_mul,div_mul_eq_mul_div]

lemma pm_const (hq : 0 < q) (x : ℝ) : periodMean q (fun _ => x) = x := by
  rw [periodMean,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀]
  positivity

lemma pm_sum {ι : Type*} (q : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    periodMean q (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, periodMean q (F i) := by
  unfold periodMean
  rw [sum_comm,sum_div]

lemma pm_shift (hf : Periodic f q) (v : ℕ) :
    periodMean q (fun z => f (z+v)) = periodMean q f := by
  induction v with
  | zero => rfl
  | succ v ih =>
    have hper : Periodic (fun z => f (z+v)) q := by
      intro n
      dsimp only
      rw [Nat.add_right_comm, hf]
    have he := period_sum_shift hper
    change ∑ z ∈ range q, f (z+1+v) = ∑ z ∈ range q, f (z+v) at he
    simp only [Nat.add_assoc, Nat.add_comm 1 v] at he
    rw [← ih,periodMean,periodMean,he]

lemma pm_multiple (hq : 0 < q) (hpq : p ∣ q) (hf : Periodic f p) :
    periodMean q f = periodMean p f := by
  obtain ⟨k,rfl⟩ := hpq
  have hk : 0 < k := Nat.pos_of_mul_pos_left hq
  have hh (l : ℕ) : ∑ z ∈ range (p*l), f z = l * ∑ z ∈ range p, f z := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Nat.mul_succ, Nat.add_comm, sum_range_add]
      have h (i : ℕ) : f (p+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [ih,Nat.cast_succ]
      ring
  rw [periodMean,periodMean,hh,Nat.cast_mul,mul_comm (p:ℝ),mul_div_mul_left]
  positivity

lemma range_bound (hq : 0 < q) (hf : Periodic f q) (hn : ∀ i, 0 ≤ f i) (H : ℕ) :
    ∑ z ∈ range H, f z ≤ ((H:ℝ) + q) * periodMean q f := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    have he : (q:ℝ) * periodMean q f = ∑ z ∈ range q, f z := by
      rw [periodMean,mul_div_cancel₀ _ (by positivity)]
    by_cases hh : H ≤ q
    · apply le_trans (sum_le_sum_of_subset_of_nonneg (range_mono hh) (fun i _ _ => hn i))
      rw [← he]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (Nat.cast_nonneg _)) (pm_nonneg hn)
    · have ht := ih (H-q) (by omega)
      have hadd : H = q+(H-q) := by omega
      conv_lhs => rw [hadd, sum_range_add]
      have h (i : ℕ) : f (q+i) = f i := by rw [Nat.add_comm,hf]
      simp_rw [h]
      rw [Nat.cast_sub (by omega : q ≤ H)] at ht
      linarith only [ht,he]

/-- The product law, including events depending jointly on the two residues. -/
lemma pm_split (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) (F : ℕ → ℕ → ℝ)
    (hp' : ∀ y, Periodic (fun x => F x y) p) (hq' : ∀ x, Periodic (F x) q) :
    periodMean (p*q) (fun z => F z z) =
      periodMean q (fun y => periodMean p (fun x => F x y)) := by
  let r : Fin (p*q) → Fin q × Fin p := fun z =>
    (⟨z.val % q, Nat.mod_lt _ hq⟩, ⟨z.val % p, Nat.mod_lt _ hp⟩)
  have hr : Bijective r := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro a b h
    have he : a.val ≡ b.val [MOD p*q] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hc).mp
        ⟨congrArg (fun x : Fin q × Fin p => x.2.val) h,
          congrArg (fun x : Fin q × Fin p => x.1.val) h⟩
    exact Fin.ext (he.eq_of_lt_of_lt a.isLt b.isLt)
  have he : ∑ z ∈ range (p*q), F z z = ∑ y ∈ range q, ∑ x ∈ range p, F x y := by
    rw [← Fin.sum_univ_eq_sum_range (fun z => F z z)]
    calc
      _ = ∑ w : Fin q × Fin p, F w.2.val w.1.val := by
        refine Fintype.sum_bijective _ hr _ _ (fun z => ?_)
        change F z.val z.val = F (z.val % p) (z.val % q)
        exact ((hp' z.val).map_mod_nat z.val).symm.trans
          ((hq' (z.val % p)).map_mod_nat z.val).symm
      _ = _ := by
        rw [Fintype.sum_prod_type]
        rw [← Fin.sum_univ_eq_sum_range (fun y => ∑ x ∈ range p, F x y)]
        exact sum_congr rfl fun y _ => Fin.sum_univ_eq_sum_range (fun x => F x y.val) p
  rw [periodMean,he,Nat.cast_mul]
  simp only [periodMean, ← sum_div]
  field_simp

lemma pm_independent (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    (hf : Periodic f p) (hg : Periodic g q) :
    periodMean (p*q) (fun z => f z * g z) = periodMean p f * periodMean q g := by
  rw [pm_split hp hq hc (fun x y => f x * g y)
    (fun y x => congrArg (fun t => t*g y) (hf x))
    (fun x y => congrArg (fun t => f x*t) (hg y))]
  simp only [pm_mul', pm_mul]

lemma coprime_moduli {P Q : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hd : Disjoint P Q) :
    (modulus P).Coprime (modulus Q) := by
  refine Nat.Coprime.prod_left fun p h => Nat.Coprime.prod_right fun q h' => ?_
  exact (Nat.coprime_primes (hp p h) (hq q h')).mpr
    (fun he => disjoint_left.mp hd h (he.symm ▸ h'))

end Chowla.Gram
