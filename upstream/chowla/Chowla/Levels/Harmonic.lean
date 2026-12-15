module

public import Chowla.Levels.Recurrence
public import Chowla.Levels.Criterion

/-! # The finite walk on actual harmonic sequences

The abstract size and pairings are instantiated on complex sequences.
It remains to supply only geometric closure of the wave class and the
local analytic estimates. The exact recurrence is automatic.
-/

@[expose] public section
noncomputable section
open Function

namespace Chowla.Levels.Harmonic

/-- Real part of the complex pairing at one integer. -/
def term (a b : ℕ → ℂ) (n : ℕ) : ℝ :=
  ((a n).re * (b n).re + (a n).im * (b n).im) / (n : ℝ)

/-- Real part of the harmonic inner product. -/
def cross (a b : ℕ → ℂ) : ℝ := ∑' n, term a b n

/-- Harmonic size of a complex sequence. -/
def size (a : ℕ → ℂ) : ℝ := Real.sqrt (cross a a)

theorem size_nonneg (a : ℕ → ℂ) : 0 ≤ size a := Real.sqrt_nonneg _

theorem term_nonneg (a : ℕ → ℂ) (n : ℕ) : 0 ≤ term a a n := by
  unfold term
  exact div_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Nat.cast_nonneg _)

theorem size_sq (a : ℕ → ℂ) : size a ^ 2 = cross a a :=
  Real.sq_sqrt (tsum_nonneg (term_nonneg a))

theorem size_scale (a : ℕ → ℂ) {t : ℝ} (ht : 0 ≤ t) : size (t • a) = t * size a := by
  have h : cross (t • a) (t • a) = t ^ 2 * cross a a := by
    rw [cross, cross, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    simp only [term, Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  rw [size, h, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht]
  rfl

theorem summable_term {a : ℕ → ℂ} (ha : HasFiniteSupport a) (b : ℕ → ℂ) :
    Summable (term a b) := by
  apply summable_of_hasFiniteSupport
  refine Set.Finite.subset ha fun n hn => ?_
  intro hz
  exact hn (by simp [term, hz])

theorem size_sub {a b : ℕ → ℂ} (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    size (a - t • b) ^ 2 = size a ^ 2 - 2 * t * cross a b + t ^ 2 * size b ^ 2 := by
  have h₁ := summable_term ha a
  have h₂ := (summable_term ha b).mul_left (2*t)
  have h₃ := (summable_term hb b).mul_left (t^2)
  simp only [size_sq, cross]
  rw [← tsum_mul_left, ← tsum_mul_left, ← h₁.tsum_sub h₂, ← (h₁.sub h₂).tsum_add h₃]
  refine tsum_congr fun n => ?_
  simp only [term, Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul]
  ring

theorem pairing_scale (f : ℕ → ℝ) (a : ℕ → ℂ) (t : ℝ) :
    pairing f (t • a) = t * pairing f a := by
  rw [pairing, pairing, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.smul_re, smul_eq_mul]
  ring

theorem pairing_sub (f : ℕ → ℝ) {a b : ℕ → ℂ}
    (ha : HasFiniteSupport a) (hb : HasFiniteSupport b) (t : ℝ) :
    pairing f (a - t • b) = pairing f a - t * pairing f b := by
  have h₁ := Band.summable_pairing f ha
  have h₂ := (Band.summable_pairing f hb).mul_left t
  unfold pairing
  rw [← tsum_mul_left, ← h₁.tsum_sub h₂]
  refine tsum_congr fun n => ?_
  simp only [Pi.sub_apply, Pi.smul_apply, Complex.sub_re, Complex.smul_re, smul_eq_mul]
  ring

/-- An admissibility predicate on complex sequences indexed by level,
support radius, and cost. -/
abbrev Tests := ℕ → ℝ → ℝ → (ℕ → ℂ) → Prop

/-- Algebraic stability of the test class itself. -/
structure Closed (D : Tests) (P : Finset ℕ) (ξ : ℝ) : Prop where
  finite {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} : D j r k a → HasFiniteSupport a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : ℕ → ℂ} : D j r k a → r ≤ r' → k ≤ k' → D j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : ℕ → ℂ} :
    D j r k a → 0 ≤ t → D j r (t*k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : ℕ → ℂ} :
    D j r k a → D j r l b → D j r (k+l) (a-b)
  lower {j : ℕ} {r k : ℝ} {a : ℕ → ℂ} :
    D (j+1) r k a → D j (r+ξ) (3*k) (Band.U P a)

/-- Harmonic model with first prime band P and second prime band Q. -/
def model (D : Tests) (P Q : Finset ℕ) : System (ℕ → ℂ) where
  test := D
  U := Band.U P
  size := size
  cross := cross
  pair j := pairing (Band.F P (Band.mark Q) j)

/-- Closure and the disjoint prime sets imply the abstract structural rules. -/
theorem Closed.rules {D : Tests} {P Q : Finset ℕ} {ξ : ℝ} (H : Closed D P ξ)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q) (hd : Disjoint P Q) :
    (model D P Q).Rules ξ where
  nonneg := size_nonneg
  weaken := H.weaken
  scale := H.scale
  sub := H.sub
  size_scale _ ht := size_scale _ ht
  size_sub t ha hb := size_sub (H.finite ha) (H.finite hb) t
  pair_scale t _ := pairing_scale _ _ t
  pair_sub t ha hb := pairing_sub _ (H.finite ha) (H.finite hb) t
  lower := H.lower
  recurrence ha := Band.recurrence hp hq hd _ (H.finite ha)

end Chowla.Levels.Harmonic

