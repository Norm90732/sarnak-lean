module

public import Chowla.Transport.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Removing the prime from a single lifted coefficient

The order-zero coordinate is handled separately in the triangular step.
At positive order j the recurrence test is at precision Q/Hʲ. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

def Detects (P U p j : ℕ) (Q H θ : ℝ) : Prop :=
  Near (Q/H^j) (θ * (p:ℝ)^j) →
    ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*Q/(P*H)^j) (b*θ)

variable {P U p J j : ℕ} {Q H x y : ℝ}

theorem Detects.whole (h : Detects P U p j Q H (x+y)) (hp : p ∈ primes P)
    (hj : 0 < j) (hj' : j ≤ J) (hH : 1 ≤ H)
    (hU : U < P) (hsize : ((2:ℝ)^J+1) * U * Q < H)
    (hx : |x * (p:ℝ)^j| * H^j ≤ Q) (hy : Whole ((p:ℝ)^j * y)) :
    Whole y := by
  obtain ⟨⟨hp₁,hp₂⟩,hp'⟩ := mem_primes.mp hp
  have hP : 0 < P := by omega
  have hH' := zero_lt_one.trans_le hH
  have hn : Near (Q/H^j) ((x+y) * (p:ℝ)^j) := by
    obtain ⟨z, hz⟩ := hy
    refine ⟨z, ?_⟩
    rw [hz, add_mul, mul_comm y, add_sub_cancel_right]
    exact (le_div_iff₀ (by positivity)).mpr hx
  obtain ⟨b, hb, hbU, a, ha⟩ := h hn
  apply Whole.remove_prime hp' hb (by omega : b < p) hy a
  have ha' := (le_div_iff₀ (by positivity : 0 < (P*H)^j)).mp ha
  have hs : (p:ℝ)^j * H^j ≤ 2^J * (P*H)^j := by
    calc
      _ ≤ (2*(P:ℝ))^j * H^j :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp₂.le) _) (by positivity)
      _ = 2^j * (P*H)^j := by rw [mul_pow, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj') (by positivity)
  have ha'' : |(p:ℝ)^j * (b*(x+y)-a)| * H^j ≤ 2^J * (U*Q) := by
    rw [abs_mul, abs_pow, Nat.abs_cast, mul_comm ((p:ℝ)^j), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans
      (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ha' (by positivity))
  have hb' : |b * (x*(p:ℝ)^j)| * H^j ≤ U*Q := by
    rw [abs_mul, Nat.abs_cast, mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hbU) hx (by positivity) (Nat.cast_nonneg _)
  have hz : |(p:ℝ)^j * (b*y-a)| * H^j ≤ ((2:ℝ)^J+1)*U*Q := by
    rw [show (p:ℝ)^j * (b*y-a) =
      (p:ℝ)^j * (b*(x+y)-a) - b*(x*(p:ℝ)^j) by ring]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity : 0 ≤ H^j)).trans ?_
    rw [add_mul]
    exact (add_le_add ha'' hb').trans_eq (by ring)
  apply (mul_lt_mul_iff_left₀ (show 0 < H^j by positivity)).mp
  rw [one_mul]
  exact (hz.trans_lt hsize).trans_le (le_self_pow₀ hH hj.ne')

end Chowla.Transport
