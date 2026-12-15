module

public import Chowla.Transport.Scalar
public import Chowla.Transport.Matrix
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Exact triangular transport on a real vector quotient

The affine pullback is inverted first. The error is automatically
small at the global scale. The provisional rational part has only
powers of p obstructing the desired denominator bound. Removing these
one degree at a time keeps the two transported factors exact. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {ι : Type*} [Fintype ι] {d : ι → ℕ} {p L q D J P U : ℕ}
  {K Q H E : ℝ} {f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)} {x y v : ι → ℝ}

def Tests (d : ι → ℕ) (P U p M : ℕ) (Q H : ℝ) (v : ι → ℝ) : Prop :=
  ∀ i, 0 < d i → ∀ m : ℕ, 0 < m → m ≤ M → Detects P U p (d i) Q H (m * v i)

omit [Fintype ι] in
lemma Tests.whole (h : Tests d P U p D Q H (x+y)) (hp : p ∈ primes P)
    (hd : ∀ i, d i ≤ J) (hH : 1 ≤ H) (hu : U < P)
    (hs : ((2:ℝ)^J+1) * U * Q < H) (hx : Smooth d (p*H) E x)
    (hq : D*E ≤ Q)
    (i : ι) (m : ℕ) (hm : 0 < m) (hm' : m ≤ D)
    (hy : Whole ((p:ℝ)^(d i) * (m*y i))) : Whole (m*y i) := by
  by_cases hi : d i = 0
  · simpa only [hi, pow_zero, one_mul] using hy
  have hdet := h i (Nat.pos_of_ne_zero hi) m hm hm'
  rw [Pi.add_apply, mul_add] at hdet
  apply hdet.whole hp (Nat.pos_of_ne_zero hi) (hd i) hH hu hs _ hy
  rw [abs_mul, abs_mul, Nat.abs_cast, abs_pow, Nat.abs_cast]
  have he' := (mul_le_mul (Nat.cast_le.mpr hm') (hx i) (by positivity) (Nat.cast_nonneg _)).trans hq
  rw [mul_pow] at he'
  exact le_of_eq_of_le (by ring) he'

theorem Triangle.grid (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hx : Smooth d (p*H) E x) (hQ : (↑(D*L^(J+1):ℕ):ℝ)*E ≤ Q)
    (hy : OnGrid q (f y))
    (hdet : Tests d P U p (D*L^(J+1)) Q H (x+y)) :
    OnGrid (q*L^(J+1)) y := by
  have down (t : ℕ) (ht : t ≤ J+1) : ∀ i, J+1 ≤ d i+t →
      Whole ((↑(q*L^t:ℕ):ℝ) * y i) := by
    induction t with
    | zero =>
      intro i hi
      have := hd i
      omega
    | succ t ih =>
      intro i hi
      have ht' : t ≤ J+1 := by omega
      have ih' := ih ht'
      obtain ⟨c,hz,hc,_,hout⟩ := h.row i
      have hsum : Whole ((↑(q*L^(t+1):ℕ):ℝ) * (∑ k, c k * y k)) := by
        rw [mul_sum]
        apply Whole.sum
        intro k _
        rcases le_or_gt (d k) (d i) with hk | hk
        · rw [hz k hk, zero_mul, mul_zero]
          exact Whole.zero
        · have hk' := (hc k).mul (ih' k (by omega))
          rw [show (↑(q*L^(t+1):ℕ):ℝ)*(c k*y k) =
            (L*c k)*((↑(q*L^t:ℕ):ℝ)*y k) by push_cast; rw [pow_succ]; ring]
          exact hk'
      have hf : Whole ((↑(q*L^(t+1):ℕ):ℝ) * f y i) := by
        rw [Nat.cast_mul, mul_comm (q:ℝ), mul_assoc]
        exact (Whole.of_nat _).mul (hy i)
      have hm : q*L^(t+1) ≤ D*L^(J+1) :=
        Nat.mul_le_mul hq' (Nat.pow_le_pow_right hL ht)
      apply hdet.whole hp hd hH hu hs hx hQ i _ (by positivity) hm
      have hz' := hf.sub hsum
      rw [hout, mul_add, add_sub_cancel_right, mul_left_comm] at hz'
      exact hz'
  exact fun i => down (J+1) le_rfl i (by omega)

/-- The global decomposition has the prescribed local components
exactly, with denominator growth independent of p. -/
theorem Triangle.pullback (h : Triangle d p L K f) (hd : ∀ i, d i ≤ J)
    (hL : 0 < L) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hq : 0 < q) (hq' : q ≤ D) (hp : p ∈ primes P)
    (hH : 1 ≤ H) (hu : U < P) (hs : ((2:ℝ)^J+1) * U * Q < H)
    (hQ : (↑(D*L^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hdet : Tests d P U p (D*L^(J+1)) Q H v)
    (hxy : f v = x+y) (hx : Smooth d H E x) (hy : OnGrid q y) :
    ∃ r : ι → ℝ, OnGrid (q*L^(J+1)) r ∧
      Smooth d (P*H) (expanded J (Fintype.card ι) K E) (v-r) ∧
      f (v-r) = x ∧ f r = y := by
  obtain ⟨r,hr⟩ := h.surjective hd (mem_primes.mp hp).2.pos hk y
  have hv : f (v-r) = x := by rw [map_sub, hxy, hr, add_sub_cancel_right]
  have ha := h.smooth hd hk he hH (x := v-r) (hv.symm ▸ hx)
  have hH' := zero_le_one.trans hH
  refine ⟨r, ?_, ha.mono (by positivity) (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (mem_primes.mp hp).1.1) hH'), hv, hr⟩
  exact h.grid hd hL hq hq' hp hH hu hs ha hQ (hr.symm ▸ hy) (by rw [sub_add_cancel]; exact hdet)

end Chowla.Transport
