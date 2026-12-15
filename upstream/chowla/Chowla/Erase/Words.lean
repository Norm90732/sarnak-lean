module

public import Chowla.Erase.Law
public import Chowla.Law.Quadratic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the prime mark on products of sliding words

For a fixed shift set, all required positions lie in a bounded number
of consecutive blocks. The time cutoff for each prime is recovered from
a single integer threshold. Clipping makes unused dictionary entries harmless.
-/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators
namespace Chowla.Law

variable {P : ℕ} {s : Finset ℕ} {C : Obs} {D : Finset (Fin P → ℝ)}

/-- Clipping has no effect on an actual unit-bounded observation. -/
lemma clip_eq_of_abs_le_one {x : ℝ} (h : |x| ≤ 1) : clip x = x := by
  obtain ⟨lo,hi⟩ := abs_le.mp h
  rw [clip, min_eq_right hi, max_eq_right lo]

namespace SlideCode

lemma cutoff_exists (P X n : ℕ) : ∃ k, n ≤ k * X ∨ 2 * P ≤ k :=
  ⟨2*P, Or.inr le_rfl⟩

/-- Ceiling of the time, truncated at the upper end of the prime band.
The definition also applies for a zero cutoff. -/
def cutoff (P X n : ℕ) : Fin (2*P+2) :=
  ⟨Nat.find (cutoff_exists P X n), by
    have h := Nat.find_min' (cutoff_exists P X n)
      (show n ≤ 2 * P * X ∨ 2 * P ≤ 2 * P from Or.inr le_rfl)
    omega⟩

lemma cutoff_le {p : ℕ} (hp : p ∈ primes P) (X n : ℕ) :
    (cutoff P X n).val ≤ p ↔ n ≤ p * X := by
  change Nat.find (cutoff_exists P X n) ≤ p ↔ _
  constructor
  · intro h
    rcases Nat.find_spec (cutoff_exists P X n) with he | he
    · exact he.trans (Nat.mul_le_mul_right X h)
    · exact ((mem_primes.mp hp).1.2.not_ge (he.trans h)).elim
  · exact fun h => Nat.find_min' (cutoff_exists P X n) (Or.inl h)

/-- Blocks needed for all positions `v+p*h`. -/
abbrev Blocks (s : Finset ℕ) := Fin (2*s.sup id + 1)

abbrev Code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :=
  Fin (2*P+2) × (Blocks s → ↥D)

lemma card_code (s : Finset ℕ) (D : Finset (Fin P → ℝ)) :
    Fintype.card (Code s D) = (2*P+2) * D.card^(2*s.sup id + 1) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]

def choose (s : Finset ℕ) (hD : Slides P C D) (X n : ℕ) : Code s D :=
  (cutoff P X n, fun k => ⟨word P C X (n + k.val * P), hD X (n + k.val * P)⟩)

def letter (hP : 0 < P) (d : Code s D) (j : ℕ) : ℝ :=
  if h : j / P < 2 * s.sup id + 1 then
    clip ((d.2 ⟨j / P,h⟩).val ⟨j % P, Nat.mod_lt j hP⟩)
  else 0

lemma abs_letter (hP : 0 < P) (d : Code s D) (j : ℕ) :
    |letter hP d j| ≤ 1 := by
  unfold letter
  split
  · exact abs_clip _
  simp

lemma position_lt (hP : 0 < P) {p v h : ℕ} (hp : p ∈ primes P)
    (hv : v ∈ range P) (hh : h ∈ s) :
    (v + p*h) / P < 2 * s.sup id + 1 := by
  refine (Nat.div_lt_iff_lt_mul hP).mpr ?_
  have hm := Nat.mul_le_mul (mem_primes.mp hp).1.2.le
    (show h ≤ s.sup id from le_sup (f := id) hh)
  have hv' := mem_range.mp hv
  rw [show (2 * s.sup id + 1)*P = P + 2*P*s.sup id by ring]
  omega

lemma letter_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n j : ℕ) (hj : j / P < 2 * s.sup id + 1) :
    letter hP (choose s hD X n) j = C X (n+j) := by
  unfold letter
  rw [dite_eq_left hj]
  change clip (C X (n + (j / P) * P + j % P)) = _
  rw [clip_eq_of_abs_le_one (hC _ _), Nat.add_assoc, Nat.mul_comm,
    Nat.add_comm (P * (j/P)), Nat.mod_add_div]

/-- Every prime reads the same blocks and the same time threshold. -/
def array (hP : 0 < P) (d : Code s D) (p v : ℕ) : ℝ :=
  (if d.1.val ≤ p then (P:ℝ) / p else 0) *
    ∏ h ∈ s, letter hP d (v+p*h)

lemma abs_array (hP : 0 < P) (d : Code s D) (p : ℕ) (hp : p ∈ primes P)
    (v : ℕ) (_hv : v ∈ range P) :
    |array hP d p v| ≤ 1 := by
  rw [array, abs_mul, abs_prod]
  refine (mul_le_of_le_one_right (abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_letter _ _ _))).trans ?_
  split
  · rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_primes.mp hp).1.1) (Nat.cast_nonneg _)
  simp

lemma array_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) {p v : ℕ} (hp : p ∈ primes P) (hv : v ∈ range P) :
    array hP (choose s hD X n) p v = factor P p X n * step s C p v X n := by
  have ht : (choose s hD X n).1.val ≤ p ↔ n ≤ p*X := cutoff_le hp X n
  rw [array, if_congr ht rfl rfl, factor, step]
  apply congrArg (fun w : ℝ => (if n ≤ p * X then (P:ℝ) / p else 0) * w)
  refine prod_congr rfl fun h hh => ?_
  rw [letter_choose hP hC hD _ _ _ (position_lt hP hp hv hh), Nat.add_assoc]

lemma primeGap_choose (hP : 0 < P) (hC : UnitBound C) (hD : Slides P C D)
    (X n : ℕ) :
    primeGap P (array hP (choose s hD X n)) n =
      marked P s C X n - unmarked P s C X n := by
  rw [primeGap, marked, unmarked, ← expect_sub_distrib]
  refine expect_congr rfl fun p hp => ?_
  rw [← expect_sub_distrib]
  refine expect_congr rfl fun v hv => ?_
  rw [array_choose hP hC hD X n hp hv, sub_mul, one_mul]

end SlideCode

/-- The unmarking estimate for a fixed finite pattern of sites. -/
theorem I_marked_sub_unmarked (u : Cut) (s : Finset ℕ) (hP : 0 < P)
    (hs : (primes P).Nonempty) (hC : UnitBound C) (hD : Slides P C D)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 3) :
    |I u (2*P) (marked P s C) - I u (2*P) (unmarked P s C)| ≤
      (2 * P : ℝ) * Erase.price (primes P).card
        ((2*P+2) * D.card^(2*s.sup id + 1)) t := by
  have h := I_abs_primeGap u (2*P) hP hs
    (A := SlideCode.array (s := s) (D := D) hP)
    (SlideCode.abs_array hP) (SlideCode.choose s hD) ht ht'
  change I u (2*P) (fun X n => |primeGap P
    (SlideCode.array hP (SlideCode.choose s hD X n)) n|) ≤ _ at h
  simp only [SlideCode.primeGap_choose hP hC hD, SlideCode.card_code,
    Nat.cast_mul, Nat.cast_ofNat] at h
  have h₁ := bdd_marked P s hC
  have h₂ := bdd_unmarked P s hC
  rw [← I_sub _ _ h₁ h₂]
  exact (abs_I_le u (2*P) (h₁.sub h₂)).trans h

end Chowla.Law
