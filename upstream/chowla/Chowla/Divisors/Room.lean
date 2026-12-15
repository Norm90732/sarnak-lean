module

public import Chowla.Divisors.Scales
public import Chowla.Divisors.Tags
public import Chowla.Divisors.Supply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter
variable {D Q : ℕ} {γ δ x : ℝ}

def ceilingPrime (m : ℕ) := 16^(m*m)

lemma Ready.space (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    16 * (ceilingPrime (order x):ℝ) * (D * (ceilingPrime (order x):ℝ)^(order x)) ≤ Q := by
  let m := order x
  let C := ceilingPrime m
  have hD := H.Dpos
  have hm := H.mpos
  have hC : 0 < C := by unfold C ceilingPrime; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast H.mpos
  have hQ1 : (1:ℝ) < Q := by exact_mod_cast hQ
  have h16 := log_le_sub_one_of_pos (show (0:ℝ) < 16 by norm_num)
  have hc : log C = (m:ℝ)^2 * log 16 := by
    unfold C ceilingPrime
    rw [Nat.cast_pow, log_pow, Nat.cast_mul]
    norm_num [sq]
  have hD' : log D ≤ (m:ℝ) := (log_le_sub_one_of_pos (Nat.cast_pos.mpr hD)).trans
    ((sub_le_self _ zero_le_one).trans (by exact_mod_cast H.m_big.2))
  change 16 * (C:ℝ) * (D * (C:ℝ)^m) ≤ Q
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,hc]
  calc
    _ ≤ 50 * (m:ℝ)^3 := by
      have hm2 : (m:ℝ) ≤ (m:ℝ)^2 := by nlinarith
      have hm3 : (m:ℝ)^2 ≤ (m:ℝ)^3 := by nlinarith only [mul_le_mul_of_nonneg_left hm2 (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
      linarith only [hm1,hm2,hm3,h16,hD',mul_le_mul_of_nonneg_left h16 (sq_nonneg (m:ℝ)),
        mul_le_mul_of_nonneg_left h16 (show 0 ≤ (m:ℝ)^3 by positivity)]

    _ ≤ exp (7*x/10) * exp (3*x/10) := by
      have he : 50 ≤ exp (7*x/10) := by linarith only [H.xbig,add_one_le_exp (7*x/10)]
      have he' : (m:ℝ)^3 ≤ exp (3*x/10) := by
        rw [show 3*x/10 = (↑(3:ℕ):ℝ)*(x/10) by norm_num; ring,exp_nat_mul]
        exact pow_le_pow_left₀ (Nat.cast_nonneg m) (order_bound x) 3
      exact mul_le_mul he he' (by positivity) (by positivity)
    _ = log Q := by
      rw [← exp_add,show 7*x/10+3*x/10=x by ring,hx,exp_log (log_pos hQ1)]

lemma Ready.pools (H : Ready D γ δ x) (hQ : 1 < Q) (hx : x = log (log Q)) :
    ∃ S : Finset ℕ, Room Q D (order x) (ceilingPrime (order x)) S ∧
      slope * x ≤ mass S ∧ mass S ≤ slope * x + 1 := by
  obtain ⟨hs,-,hlog⟩ := H.supply
  obtain ⟨S,hp,hlo,hhi⟩ := small_supply H.m_big.1 (show 0 < slope*x by linarith) hlog
  have h8 := H.m_big.1
  have hm : order x ≤ order x * order x := Nat.le_mul_self _
  have hm' : order x < 16^(order x) := Nat.lt_two_pow_self.trans_le
    (Nat.pow_le_pow_left (by norm_num) _)
  have hd : D ≤ 16^(order x) := H.m_big.2.trans hm'.le
  refine ⟨S,⟨H.Dpos, hd.trans (Nat.pow_le_pow_right (by norm_num) hm),?_,H.space hQ hx,?_⟩,hlo,hhi⟩
  · exact le_trans (by norm_num : 100000000 ≤ (16:ℕ)^8)
      (Nat.pow_le_pow_right (by norm_num) (h8.trans hm))
  · intro p hp'
    obtain ⟨p₁,p₂,p₃⟩ := hp p hp'
    have h16 : 16 ≤ 16^(order x) := by
      simpa using Nat.pow_le_pow_right (n:=16) (by norm_num) (show 1 ≤ order x by omega)
    exact ⟨p₁,h16.trans_lt p₂,hd.trans_lt p₂,(hm'.trans p₂).le,p₃⟩

end Chowla.Divisors
