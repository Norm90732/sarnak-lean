module

public import Chowla.Rows.Record
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Bounds and identities for the reference weights -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)
variable {J : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

def maxWeight (P : ℕ) (B R : ℝ) : ℝ := B*(1 + R + 5*P)

/-- Lower measure after the choices inside a fixed suffix have been averaged. -/
def lowerW [DecidableEq J] (b : J → Bin) (W : ℕ → ℝ) (P n : ℕ) : ℝ :=
  W n * (1 + Fixed.A b n + Fixed.V b n + top P n)

def upperW (b : J → Bin) (W : ℕ → ℝ) (n : ℕ) : ℝ :=
  W n * Fixed.L b n

namespace Setting
variable (s : Setting M P H m b W B R δ)
include s

theorem cap_nonneg : 0 ≤ maxWeight P B R := by
  have := s.B_nonneg
  have := s.R_nonneg
  unfold maxWeight
  positivity

theorem fullD_mul (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) (Fixed.d b c*n) = full W (Fixed.U b c) (top P) n := by
  rw [full, s.Wd, s.separate.U_mul, (top_flags P).mul (fun _ h => (s.composite_prime c h).symm)]
  rfl

theorem fullD_bound (c : Fixed.Choice b) (n) :
    full W (Fixed.U b c) (top P) n ≤ maxWeight P B R := by
  have ht := top_nonneg P n
  have hu := Fixed.U_nonneg b c n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith [(Fixed.U_le b c n).trans s.cap, top_le P n, Nat.cast_nonneg (α := ℝ) P]

theorem trainD_bdd (c : Fixed.Choice b) : Bdd fun _ n => trainD b W c n :=
  (s.composite c).tilt_bdd (s.U_aux c)

theorem trainD_nonneg (c : Fixed.Choice b) (n) : 0 ≤ trainD b W c n :=
  (s.composite c).tilt_nonneg (s.U_aux c) n

theorem trainP_bdd (hp : p ∈ primes P) (c : Fixed.Choice b) :
    Bdd fun _ n => trainP b W p c n :=
  (s.prime hp).mark_bdd.mul
    <| ((Depends.mark _).of_dvd ((d_dvd b c).trans s.suffix_dvd)).bdd

theorem trainP_nonneg (hp : p ∈ primes P) (c : Fixed.Choice b) (n) :
    0 ≤ trainP b W p c n := mul_nonneg ((s.prime hp).mark_nonneg _) (Erase.mark_nonneg _ _)

theorem errD_nonneg (c : Fixed.Choice b) {N : ℕ} {Y a : Block N} (u : Cut) (k : ℕ)
    (ha : One a) (hy : One Y) : 0 ≤ err u k (trainD b W c) a Y :=
  err_nonneg u k (s.trainD_bdd c) (s.trainD_nonneg c) ha hy

omit [NeZero M] s in
theorem prime_swap (c : Fixed.Choice b) (n) :
    (𝔼 p ∈ primes P, trainP b W p c n) = tilt (Fixed.d b c) W (top P) n := by
  unfold trainP tilt rowWeight top markMean
  rw [← expect_mul, ← expect_mul]
  ring

theorem W_bdd : Bdd fun _ n => W n := (s.depends.of_dvd s.base_dvd).bdd

theorem upper_bdd : Bdd fun _ n => upperW b W n :=
  s.W_bdd.mul ((Fixed.L_dep b).of_dvd s.suffix_dvd).bdd

theorem upper_nonneg (n) : 0 ≤ upperW b W n :=
  mul_nonneg (s.nonneg _) (Fixed.L_nonneg _ _)

variable [DecidableEq J]

theorem fullP_mul (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) (p*n) = full W (Fixed.V b) (otherMark P p) n := by
  have hc (r) (hr : r ∈ (primes P).erase p) : r.Coprime p :=
    (Nat.coprime_primes (mem_primes.mp (mem_of_mem_erase hr)).2 (mem_primes.mp hp).2).mpr
      (mem_erase.mp hr).1
  rw [full, s.Wp p hp, s.separate.V_flags.mul (fun _ h => (s.prime_suffix hp h).symm),
    (other_flags P p).mul hc]
  rfl

theorem V_le (n) : Fixed.V b n ≤ 3*(P:ℝ) := by
  unfold Fixed.V
  refine (expect_le_expect (g := fun _ => (3:ℝ)*P) ?_).trans_eq (Fintype.expect_const _)
  intro c _
  unfold Erase.mark
  split
  · exact_mod_cast s.hi c
  positivity

theorem fullP_bound (hp : p ∈ primes P) (n) :
    full W (Fixed.V b) (otherMark P p) n ≤ maxWeight P B R := by
  have ht := other_nonneg P p n
  have hv := (s.V_aux hp).nonneg n
  refine mul_le_mul (s.bound n) ?_ (by positivity) s.B_nonneg
  linarith only [s.V_le n, (other_le P p n).trans (top_le P n), s.R_nonneg]

omit [NeZero M] s in
theorem A_nonneg (n) : 0 ≤ Fixed.A b n :=
  expect_nonneg fun _ _ => Fixed.U_nonneg _ _ _

theorem V_nonneg (n) : 0 ≤ Fixed.V b n :=
  (s.separate.V_density s.suffix_dvd).nonneg n

theorem lower_bdd : Bdd fun _ n => lowerW b W P n := by
  have hA := bdd_expect univ (fun c _ n => Fixed.U b c n)
    (fun c _ => (s.U_aux c).depends.bdd)
  have hV := ((s.separate.V_density s.suffix_dvd).depends.of_dvd s.suffix_dvd).bdd
  have ht := (top_flags P).depends s.prime_dvd
  exact s.W_bdd.mul ((((bdd_const 1).add hA).add hV).add ht.bdd)

theorem lower_nonneg (n) : 0 ≤ lowerW b W P n :=
  mul_nonneg (s.nonneg _) (add_nonneg (add_nonneg
    (add_nonneg zero_le_one (A_nonneg (b := b) n)) (s.V_nonneg n)) (top_nonneg _ _))

theorem lowerD (n) :
    (𝔼 c, full W (Fixed.U b c) (top P) n) ≤ lowerW b W P n := by
  simp only [full, ← mul_expect, expect_add_distrib, Fintype.expect_const]
  unfold lowerW Fixed.A
  exact mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_right (s.V_nonneg n)) le_rfl)
    (s.nonneg n)

theorem lowerP (p n) : full W (Fixed.V b) (otherMark P p) n ≤ lowerW b W P n := by
  refine mul_le_mul_of_nonneg_left ?_ (s.nonneg n)
  linarith only [A_nonneg (b := b) n, other_le P p n]

theorem upperD (n) :
    (𝔼 c, trainD b W c n) = upperW b W n := by
  rw [upperW, s.separate.L_eq, mul_expect]
  refine expect_congr rfl fun c _ => ?_
  unfold trainD tilt rowWeight
  ring

omit [NeZero M] s in
theorem trainP_avg (p n) : (𝔼 c, trainP b W p c n) = tilt p W (Fixed.V b) n := by
  unfold trainP tilt Fixed.V
  rw [mul_expect]

end Setting
end Chowla.Rows
