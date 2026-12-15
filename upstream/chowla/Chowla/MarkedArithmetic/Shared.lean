module

public import Chowla.MarkedArithmetic.Radical
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real
variable {κ ι : Type} [Fintype κ] [Fintype ι]
variable {A : ι → Finset ℕ} {P U H N : ℝ}

/-- The exceptional primes are the prime divisors of nonzero pair differences. -/
def bad (z : κ → ℤ) := (univ : Finset (κ × κ)).biUnion
  (fun e => (z e.1 - z e.2).natAbs.primeFactors)

lemma bad_mem {z : κ → ℤ} (hz : Function.Injective z) {i j : κ} (hij : i ≠ j)
    {p : ℕ} (hp : p.Prime) (hd : (p:ℤ) ∣ z i-z j) :
    p ∈ bad z := by
  refine mem_biUnion.mpr ⟨(i,j),mem_univ _,Nat.mem_primeFactors.mpr ⟨hp,?_,?_⟩⟩
  · simpa using Int.natAbs_dvd_natAbs.mpr hd
  · exact Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr (hz.ne hij))

lemma card_factors_le {n : ℕ} {L : ℝ} (hL : 0 ≤ L) (hn : (n:ℝ) ≤ exp L) :
    (n.primeFactors.card:ℝ) ≤ 2*L := by
  rcases Nat.eq_zero_or_pos n with h|h
  · simp only [h,Nat.primeFactors_zero,card_empty,Nat.cast_zero]; positivity
  have h2 : 2^(n.primeFactors.card) ≤ n := by
    apply le_trans _ (Nat.le_of_dvd h (Nat.prod_primeFactors_dvd n))
    rw [← prod_const]
    exact prod_le_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have he := log_le_log (show (0:ℝ) < 2^n.primeFactors.card by positivity)
    ((show (2:ℝ)^n.primeFactors.card ≤ n by exact_mod_cast h2).trans hn)
  rw [log_pow,log_exp] at he
  have hlog := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by positivity)
  rw [log_inv] at hlog
  have hh : (1:ℝ)/2 ≤ log 2 := by linarith only [hlog]
  linarith only [he,mul_le_mul_of_nonneg_left hh
    (Nat.cast_nonneg n.primeFactors.card : (0:ℝ) ≤ n.primeFactors.card)]

lemma bad_card {z : κ → ℤ} {L : ℝ} (hL : 0 ≤ L)
    (hz : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ exp L) :
    ((bad z).card:ℝ) ≤ (Fintype.card κ:ℝ)^2 * (2*L) := by
  unfold bad
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  have he : (Fintype.card κ:ℝ)^2 * (2*L) = ∑ _i : κ × κ, 2*L := by
    simp [Fintype.card_prod,sq]
  rw [he]
  exact sum_le_sum fun i _ => card_factors_le hL (hz i.1 i.2)

def row (v : κ → Tuple A) := fun k => modulus (v k)

omit [Fintype κ] in
lemma slot_dvd (v : κ → Tuple A) (k : κ) (i : ι) : (v k i:ℕ) ∣ row v k :=
  dvd_prod_of_mem (fun i => (v k i:ℕ)) (mem_univ i)

lemma Data.coset (h : Data A P U H N) (v : κ → Tuple A) (z : κ → ℤ)
    {x y : ℤ} (hx : ∀ k, (row v k:ℤ) ∣ x+z k) (hy : ∀ k, (row v k:ℤ) ∣ y+z k) :
    (rad (primes (flatten κ A v)):ℤ) ∣ x-y := by
  apply rad_dvd (fun p hp => ((h.matrix κ).mem _ hp).1)
  intro p hp
  obtain ⟨⟨k,i⟩,_,rfl⟩ := mem_image.mp hp
  have hd := Int.natCast_dvd_natCast.mpr (slot_dvd v k i)
  simpa only [add_sub_add_right_eq_sub] using! hd.trans (dvd_sub (hx k) (hy k))

lemma Data.event_upper (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (a : ℤ) (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (hsol : ∀ x : ℤ, (∀ k, (row v k:ℤ) ∣ x+z k) →
      (rad (primes (flatten κ A v)):ℝ)⁻¹ ≤ c) :
    ∑ t ∈ range n, event (row v) z (a+t) ≤ 1 + n*c := by
  by_cases hx : ∃ x : ℤ, ∀ k, (row v k:ℤ) ∣ x+z k
  · obtain ⟨x,hx⟩ := hx
    let d := rad (primes (flatten κ A v))
    have hd : 0 < d := rad_pos (fun p hp => ((h.matrix κ).mem _ hp).1)
    calc
      (∑ t ∈ range n, event (row v) z (a+t)) ≤ ∑ t ∈ range n, if (d:ℤ) ∣ a-x+t then (1:ℝ) else 0 := by
        apply sum_le_sum
        intro t ht
        by_cases ht' : ∀ k, (row v k:ℤ) ∣ a+t+z k
        · rw [event_yes ht',← add_sub_right_comm a (t:ℤ) x, ite_eq_left (h.coset v z ht' hx)]
        · rw [event_no ht']
          split <;> simp
      _ ≤ n * (d:ℝ)⁻¹ + 1 := Divisors.sum_shift_dvd_le _ _ hd
      _ ≤ _ := by
        rw [add_comm]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hsol x hx) (by positivity))
  · push Not at hx
    have hzero (t : ℕ) : event (row v) z (a+t) = 0 :=
      event_no (fun hh => by obtain ⟨k,hk⟩ := hx (a+t); exact hk (hh k))
    simp only [hzero,sum_const_zero]
    positivity

/-- A repeated label in two different rows is the only obstruction to
the exact independent density formula. Repeated labels within one row
are kept with their full powers, covered by Chinese remaindering. -/
lemma Data.event_distinct (h : Data A P U H N) (v : κ → Tuple A)
    (z : κ → ℤ) (hz : Function.Injective z) (a : ℤ) (n : ℕ) :
    |(∑ t ∈ range n, event (row v) z (a+t)) -
      n * (modulus (flatten κ A v):ℝ)⁻¹| ≤
      1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hc : 0 ≤ P⁻¹ * cost (bad z) (primes (flatten κ A v)) :=
    mul_nonneg (by positivity) (cost_nonneg ..)
  by_cases hne : ∀ k m : κ, k ≠ m → ∀ i j : ι, (v k i:ℕ) ≠ v m j
  · have hco : Pairwise (Function.onFun Nat.Coprime (row v)) := by
      intro k m hkm
      apply Nat.Coprime.prod_right (s:=fun j => (v m j:ℕ))
      intro j _
      apply Nat.Coprime.prod_left (s:=fun i => (v k i:ℕ))
      intro i _
      exact (Nat.coprime_primes (h.prime _ _ (v k i).property)
        (h.prime _ _ (v m j).property)).mpr (hne _ _ hkm _ _)
    rw [modulus_flatten]
    exact (abs_sum_event_crt (fun k => h.mod_pos (v k)) hco z a n).trans
      (le_add_of_nonneg_right (by positivity))
  · push Not at hne
    obtain ⟨k,m,hkm,i,j,he⟩ := hne
    have H1 := (h.matrix κ).repeated_saving (bad z) (flatten κ A v)
      (show (k,i) ≠ (m,j) from fun e => hkm (congrArg Prod.fst e)) he
    have H2 : ∑ t ∈ range n, event (row v) z (a+t) ≤
        1 + n * (P⁻¹ * cost (bad z) (primes (flatten κ A v))) := by
      apply h.event_upper _ _ _ _ hc
      intro x hx
      have hk := (Int.natCast_dvd_natCast.mpr (slot_dvd v k i)).trans (hx k)
      have hm := (Int.natCast_dvd_natCast.mpr (slot_dvd v m j)).trans (hx m)
      rw [← he] at hm
      have hd := dvd_sub hk hm
      rw [add_sub_add_left_eq_sub] at hd
      have hb := bad_mem hz hkm (h.prime _ _ (v k i).property) hd
      have hmem : (v k i:ℕ) ∈ primes (flatten κ A v) :=
        mem_image.mpr ⟨(k,i),mem_univ _,rfl⟩
      exact cost_saving _ _ (fun p hp => ((h.matrix κ).mem _ hp).1) hb hmem
        (h.minimum _ _ (v k i).property) hp
    have hl : 0 ≤ ∑ t ∈ range n, event (row v) z (a+t) :=
      sum_nonneg fun _ _ => event_nonneg _ _ _
    exact abs_le.mpr ⟨by linarith only [hl,mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg n)],
      (sub_le_self _ (by positivity)).trans H2⟩

end Chowla.MarkedArithmetic
