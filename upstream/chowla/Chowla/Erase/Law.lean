module

public import Chowla.Law.Band
public import Chowla.Erase.Approximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # Prime deletion in an ordinary cutoff law

The entire dictionary may depend on the cutoff. At a given position the
selector may read all the residues before choosing the dictionary entry.
The cost comes from the cardinality bound and from the time mass.
-/

@[expose] public section
noncomputable section
open Filter Finset
open scoped BigOperators Topology
namespace Chowla.Law

/-- The normalized discrepancy on a single real array. -/
def primeGap (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p ∈ primes P, 𝔼 v ∈ range P, (Erase.mark p (n+v) - 1) * A p v

lemma primeGap_abs (P : ℕ) (A : ℕ → ℕ → ℝ) (n : ℕ) :
    |primeGap P A n| =
      ‖Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n‖ := by
  have he : (primeGap P A n : ℂ) =
      Erase.discrepancy P (primes P) (fun p v => (A p v : ℂ)) n := by
    simp only [primeGap, expect_eq_sum_div_card, Erase.discrepancy, Erase.row,
      card_range, Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [← he, Complex.norm_real, Real.norm_eq_abs]

variable {P : ℕ} {D : Type*} {t : ℝ}

lemma primeGap_bound (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : ℕ → ℕ → ℝ} (hA : ∀ p ∈ primes P, ∀ v ∈ range P, |A p v| ≤ 1) (n : ℕ) :
    |primeGap P A n| ≤ 3 := by
  rw [primeGap_abs]
  apply Erase.norm_discrepancy_three hP hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
  intro p hp v hv
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hA p hp v hv

lemma bdd_primeGap (hP : 0 < P) (hs : (primes P).Nonempty)
    {A : D → ℕ → ℕ → ℝ} (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) : Bdd (fun X n => primeGap P (A (pick X n)) n) :=
  ⟨3, fun X n => primeGap_bound hP hs (hA (pick X n)) n⟩

/-- Real prime deletion, uniform in a cutoff-dependent dictionary. -/
theorem I_abs_primeGap_family (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : ℕ → D → ℕ → ℕ → ℝ}
    (hA : ∀ X d, ∀ p ∈ primes P, ∀ v ∈ range P, |A X d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |primeGap P (A X (pick X n)) n|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t := by
  let : Nonempty D := ⟨pick 0 0⟩
  let f : Obs := fun X n => |primeGap P (A X (pick X n)) n|
  have hf : Bdd f := by
    refine ⟨3, fun X n => ?_⟩
    rw [abs_abs]
    exact primeGap_bound hP hs (hA _ _) n
  change I u b f ≤ _
  by_cases hb : b = 0
  · subst b
    rw [I_congr u 0 (g := fun _ _ => 0) (fun X n hn hx => by omega), I_zero]
    simp
  have hb' : 0 < b := Nat.pos_of_ne_zero hb
  let S := primes P
  let q := Erase.modulus S
  let c := Erase.price S.card (Fintype.card D) t
  have hmul : Tendsto (fun X => b*X) (u.U : Filter ℕ) atTop :=
    (tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X hb') tendsto_id).mono_left u.large
  have hq := (tendsto_const_div_atTop_nhds_zero_nat (q : ℝ)).comp hmul
  have hT : Tendsto (fun X => (b : ℝ) * ((1 + (q : ℝ) / ((b*X : ℕ) : ℝ)) * c))
      (u.U : Filter ℕ) (𝓝 ((b : ℝ) * c)) := by
    simpa only [Function.comp_apply, add_zero, one_mul] using
      (((tendsto_const_nhds (x := (1 : ℝ))).add hq).mul_const c).const_mul (b : ℝ)
  apply le_of_tendsto_of_tendsto (tendsto_I u b hf) hT
  filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
  let G (d : D) (p v : ℕ) : ℂ := A X d p v
  have hg : Erase.Bounded P S G := by
    intro d p hp v hv
    simp only [G, Complex.norm_real, Real.norm_eq_abs]
    exact hA X d p hp v hv
  have he : raw b f X = b * mean (b*X)
      (fun n => ‖Erase.discrepancy P S (G (pick X n)) n‖) := by
    have hbR : 0 < (b : ℝ) := by exact_mod_cast hb'
    simp only [raw, f, primeGap_abs, S, G, mean, Nat.cast_mul]
    field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (Erase.adaptive_ordinary_bound hP
    (fun p hp => (mem_primes.mp hp).2) hs
    (fun p hp => ⟨(mem_primes.mp hp).1.1, (mem_primes.mp hp).1.2.le⟩)
    hg (pick X) ht ht' (Nat.mul_pos hb' hX)) (Nat.cast_nonneg _)

/-- Real prime deletion for any selector, including selectors observing the full sample. -/
theorem I_abs_primeGap (u : Cut) (b : ℕ) (hP : 0 < P) (hs : (primes P).Nonempty)
    [Fintype D] {A : D → ℕ → ℕ → ℝ}
    (hA : ∀ d, ∀ p ∈ primes P, ∀ v ∈ range P, |A d p v| ≤ 1)
    (pick : ℕ → ℕ → D) (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    I u b (fun X n => |𝔼 p ∈ primes P, 𝔼 v ∈ range P,
      (Erase.mark p (n+v) - 1) * A (pick X n) p v|) ≤
      b * Erase.price (primes P).card (Fintype.card D) t :=
  I_abs_primeGap_family u b hP hs (A := fun _ => A) (fun _ => hA) pick ht ht'

end Chowla.Law
