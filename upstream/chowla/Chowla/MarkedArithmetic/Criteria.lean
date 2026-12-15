module

public import Chowla.MarkedArithmetic.Direct
public import Chowla.MarkedArithmetic.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

variable {T i n M k d C : ℕ} {P U H N L p B : ℝ}

/-- Arithmetic bounds suffice with the short cyclic group of size 2*M. -/
theorem Envelope.feasible (e : Envelope T i n P U H N L p)
    (hc : 2 ≤ C) (hb : 0 ≤ B)
    (hM : P ≤ M) (hm : (M:ℝ) ≤ exp L)
    (hP : exp (5*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B)) ≤ P)
    (hT : 2^(d+1)+k ≤ T) (hk : 4*(↑(2^(d+1):ℕ):ℝ)*((p+C)^C+B) ≤ p*k) :
    Feasible d C i (2^(d+1)*i) M (2*M) n k p B P U H N L := by
  let q := (p+C)^C+B
  let R : ℕ := 2^(d+1)
  have hq : p ≤ q := by
    have hp : 1 ≤ p+C := by linarith only [e.big, Nat.cast_nonneg C (α:=ℝ)]
    exact ((le_add_of_nonneg_right (Nat.cast_nonneg C)).trans
      (le_self_pow₀ hp (by omega : C ≠ 0))).trans (le_add_of_nonneg_right hb)
  have hpp : 8 ≤ p := by linarith only [e.big]
  have hR : 2 ≤ R := by
    unfold R
    rw [pow_succ]
    have : 1 ≤ 2^d := Nat.one_le_two_pow
    omega
  have hk' : R ≤ k := by
    have he : (R:ℝ)*p ≤ R*q := mul_le_mul_of_nonneg_left hq (by positivity)
    have hz : 0 ≤ (R:ℝ)*p := mul_nonneg (by positivity) (by linarith)
    have hk0 : 4*(R:ℝ)*q ≤ p*k := hk
    have hrk : (R:ℝ) ≤ k := le_of_mul_le_mul_left
      (by linarith only [he,hz,hk0]) (by linarith only [hpp] : 0 < p)
    exact_mod_cast hrk
  have h1 : 1 ≤ M := by exact_mod_cast e.PP.trans hM
  have h2 : (2:ℝ) ≤ exp q := by linarith only [hpp,hq,add_one_le_exp q]
  have hs : Scales M (2*M) R k p q :=
    ⟨hpp,hq,by omega,hk,by omega,by
      push_cast
      linarith only [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)]⟩
  refine ⟨le_rfl,le_rfl,e.LL,hm,hs,e.second (by omega), e.high hT hR hk',?_⟩
  have hv := e.cube (show R ≤ T by omega) (show 1 ≤ R by omega) hq hP
    (hM.trans (Nat.cast_le.mpr (show M ≤ 2*M by omega)))
  rw [show (R:ℝ) = (2:ℝ)^(d+1) by simp [R]] at hv
  simpa only [R,q,powerCost,cubeCost,Nat.cast_pow,Nat.cast_ofNat] using! hv

end Chowla.MarkedArithmetic
