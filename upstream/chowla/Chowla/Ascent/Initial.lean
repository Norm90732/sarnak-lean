module

public import Chowla.Ascent.Interface
public import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Starting the recursion at the supplied divisor dictionary -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε U V : ℝ} {A : Finset ℕ}

def initialWeight (h : Sample.SeedWeights A U V ε Q) : Weight where
  M := (2*Q).factorial
  pos := Nat.factorial_pos _
  W := fun z => Divisors.W A U V z
  nonneg := h.nonneg
  periodic := h.period
  invariant := h.invariant
  mass := fun u k => (h.average u k).2

def start (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)) : State :=
  ⟨Q^2, Q, initialWeight h, a⟩

theorem log_factorial (N : ℕ) (h : 0 < N) :
    Real.log (N.factorial:ℝ) ≤ (N:ℝ)^2 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast h
  have hm := Real.log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos N))
    (Nat.cast_le.mpr (Nat.factorial_le_pow N))
  rw [Nat.cast_pow, Real.log_pow] at hm
  rw [sq]
  exact hm.trans (mul_le_mul_of_nonneg_left
    ((Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)) hn.le)

theorem valid_start (hQ : Large Q) (h : Sample.SeedWeights A U V ε Q)
    (a : Code (Q^2)) (ha : a.cost ≤ (Q:ℝ)^2 * Sample.rho₀ Q / (V / Divisors.mass A)) :
    (start h a).Valid Q (V / Divisors.mass A) 0 := by
  have hbase := hQ.ranges.base
  have ht : Q ≤ Q^2 := by rw [sq]; exact Nat.le_mul_self _
  refine ⟨h.hQ, ht, by rw [pow_zero, pow_one]; exact ht, ?_, ?_, ?_, h.bound, ?_⟩
  · change ((Q^2:ℕ):ℝ) ≤ _
    rw [zero_mul, Nat.cast_pow]
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (by norm_num : (1 : ℝ) ≤ 2)) 2).trans hbase
  · rw [zero_mul]
    exact (log_factorial (2*Q) (Nat.mul_pos (by decide) h.hQ)).trans (by
      push_cast; exact hbase)
  · intro p hp hd
    rw [zero_mul]
    have hl : p ≤ 2*Q := hp.dvd_factorial.mp hd
    have hq : 1 ≤ 2*(Q:ℝ) := by
      have hq' := hQ.q1
      linarith
    exact le_trans (by exact_mod_cast hl : (p:ℝ) ≤ 2*(Q:ℝ))
      ((le_self_pow₀ hq (by decide : (2:ℕ) ≠ 0)).trans hbase)
  · change a.cost ≤ (↑(Q^2):ℝ) * rho Q 0 / B Q _ 0
    rwa [rho_zero, B_zero, Nat.cast_pow]

theorem start_of_seed (u : Cut) (hQ : Large Q) (hs : Sample.Seed u 128 ε Q) :
    ∃ (A : Finset ℕ) (U V : ℝ) (h : Sample.SeedWeights A U V ε Q) (a : Code (Q^2)),
      (start h a).Valid Q (V / Divisors.mass A) 0 ∧
      √((start h a).error u) ≤ e Q ε 0 := by
  obtain ⟨A,U,V,book,read,h,hm,hb,hc,hr⟩ := hs
  let a : Code (Q^2) := ⟨book,read,hm,hb⟩
  refine ⟨A,U,V,h,a,valid_start hQ h a hc, ?_⟩
  rw [e]
  apply Real.sqrt_le_sqrt
  change risk u (128*Q) (initialWeight h).W a ≤ ε / 128
  rw [Nat.mul_comm 128]
  by_contra! hbad
  let δ := risk u (Q*128) (initialWeight h).W a - ε / 128
  have hd : 0 < δ := sub_pos.mpr hbad
  have he : risk u (Q*128) (initialWeight h).W a ≤ (16*δ+ε) / 128 := by
    refine le_of_tendsto (tendsto_err u (Q*128) (initialWeight h).bdd a) ?_
    filter_upwards [eventually_fit u (2*Q*128) hd] with f hf
    rw [err_eq_risk]
    refine le_trans (div_le_div_of_nonneg_right (hr hf le_rfl) (by positivity)) ?_
    have hq := h.hQ
    exact le_of_eq (by push_cast; field_simp)
  unfold δ at hd he
  linarith only [hd, he]

end Chowla.Ascent
