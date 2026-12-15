module

public import Chowla.Prefix.Scale
public import Chowla.Prefix.Average
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-! # Combining the initial divisor prior with the prefix slots

The conditional labels are pairs of an initial divisor and a uniformly
sampled prime tuple. The product of the initial mark and the new prime
marks is the mark of their product. In the averaged extra weight the
initial divisor prior sums out completely.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}

/-- The hidden initial divisor and one prime from each selected bin. -/
abbrev Hidden (Z : Seed Q) (s : ι → Slot) (a : Label s) :=
  Z.Letter × Fixed.Choice (chosen s a)

/-- The product of the initial prior and the conditional uniform law. -/
def joint (Z : Seed Q) (s : ι → Slot) (a : Label s) (z : Hidden Z s a) : ℝ :=
  Z.prior z.1 / (Fintype.card (Fixed.Choice (chosen s a)) : ℝ)

theorem joint_mul (Z : Seed Q) (s : ι → Slot) (a : Label s) (f : Z.Letter → ℝ)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * (f z.1 * g z.2) =
      (∑ d, Z.prior d * f d) * (𝔼 c, g c) := by
  rw [Fintype.sum_prod_type, Fintype.expect_eq_sum_div_card, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_div_assoc, mul_sum, sum_div]
  refine sum_congr rfl fun c _ => ?_
  dsimp only [joint]
  ring

theorem joint_extra (Z : Seed Q) (s : ι → Slot) (a : Label s)
    (g : Fixed.Choice (chosen s a) → ℝ) :
    ∑ z, joint Z s a z * g z.2 = 𝔼 c, g c := by
  simpa only [one_mul, mul_one, Z.prior_sum] using joint_mul Z s a (fun _ => 1) g

theorem joint_sum (Z : Seed Q) (s : ι → Slot) (a : Label s) :
    ∑ z, joint Z s a z = 1 := by
  simpa only [mul_one, Fintype.expect_const] using joint_extra Z s a (fun _ => 1)

namespace Scale

variable (G : Scale s Q P K)
include G

omit [DecidableEq ι] in
theorem letter_coprime (Z : Seed Q) (d : Z.Letter) {r : ℕ} (hr : r ∈ StageBins.S s) :
    r.Coprime d.val :=
  ((G.seed_coprime.of_dvd_left (Z.d_dvd d)).of_dvd_right
    (StageBins.prime_dvd_q s hr)).symm

omit [DecidableEq ι] in
theorem product_coprime (Z : Seed Q) (a : Label s) (z : Hidden Z s a) :
    z.1.val.Coprime (Fixed.d (chosen s a) z.2) :=
  Nat.Coprime.prod_right fun i _ =>
    (G.letter_coprime Z z.1 (StageBins.subset s a
      (mem_biUnion.mpr ⟨i, mem_univ _, (z.2 i).property⟩))).symm

theorem full_eq (Z : Seed Q) (a : Label s) (n : ℕ) :
    (∑ z, joint Z s a z *
      (Erase.mark (z.1.val * Fixed.d (chosen s a) z.2) n * Fixed.U (chosen s a) z.2 n)) =
      Z.uncut n * Fixed.L (chosen s a) n := by
  rw [Z.uncut_eq, (G.separate.fixed a).L_eq, ← joint_mul Z s a
    (fun d => Erase.mark d.val n)
    (fun c => Erase.mark (Fixed.d (chosen s a) c) n * Fixed.U (chosen s a) c n)]
  exact sum_congr rfl fun z _ => by rw [mark_mul_of_coprime (G.product_coprime Z a z), mul_assoc]

omit [DecidableEq ι] in
theorem chosen_dvd (a : Label s) : Fixed.q (chosen s a) ∣ (3*K).factorial :=
  (StageBins.chosen_q_dvd s a).trans G.q_dvd

omit [DecidableEq ι] in
theorem extra_mul (Z : Seed Q) (a : Label s) (z : Hidden Z s a) (n : ℕ) :
    Fixed.U (chosen s a) z.2 (z.1.val * Fixed.d (chosen s a) z.2 * n) =
      Fixed.U (chosen s a) z.2 n := by
  have h (r : ℕ) (hr : r ∈ Fixed.off (chosen s a) z.2) : r.Coprime z.1.val :=
    G.letter_coprime Z z.1 (StageBins.subset s a (Fixed.off_subset _ _ hr))
  rw [Nat.mul_assoc, (Fixed.U_flags _ _).mul h, (G.separate.fixed a).U_mul]

omit [DecidableEq ι] in
theorem extra_prime {p : ℕ} (hp : p ∈ primes P) (a : Label s)
    (c : Fixed.Choice (chosen s a)) (n : ℕ) :
    Fixed.U (chosen s a) c (p*n) = Fixed.U (chosen s a) c n :=
  (Fixed.U_flags _ _).mul
    (fun r hr => G.top_coprime hp r (StageBins.subset s a (Fixed.off_subset _ _ hr))) n

/-- Concrete prefix data formed from the output of the initial construction
and the slots through the end of the prefix. -/
def family (Z : Seed Q) : Family (Label s) (Hidden Z s) P where
  q := StageBins.prior s
  w := joint Z s
  H := G.H
  T := G.T
  d a z := z.1.val * Fixed.d (chosen s a) z.2
  U a z := Fixed.U (chosen s a) z.2
  W a n := Z.weight n * Fixed.L (chosen s a) n
  M := (3*K).factorial
  hM := Nat.factorial_pos _
  q_nonneg := StageBins.prior_nonneg s
  w_nonneg _ _ := div_nonneg (Z.prior_nonneg _) (Nat.cast_nonneg _)
  q_sum := StageBins.prior_sum s
  w_sum := joint_sum Z s
  T_pos := G.time_pos
  T_le := G.time_le
  d_lo a z := (G.lo a z.2).trans
    (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).1)
  d_hi a z := (Nat.mul_le_mul_right _ (Z.window z.1.val z.1.property).2.le).trans (G.hi a z.2)
  U_nonneg _ _ _ := Fixed.U_nonneg _ _ _
  U_mod a z := (Fixed.U_dep _ z.2).of_dvd (G.chosen_dvd a)
  U_d := G.extra_mul Z
  U_p _ hp a z := G.extra_prime hp a z.2
  W_nonneg _ _ := mul_nonneg (Z.weight_nonneg _) (Fixed.L_nonneg _ _)
  W_le a n := (mul_le_mul_of_nonneg_right (Z.weight_le n) (Fixed.L_nonneg _ _)).trans_eq
    (G.full_eq Z a n).symm

theorem W_prime (Z : Seed Q) {p : ℕ} (hp : p ∈ primes P) (a : Label s) (n : ℕ) :
    (G.family Z).W a (p*n) = (G.family Z).W a n := by
  have h := (mem_primes.mp hp).2.coprime_factorial_of_lt
    ((G.start_le.trans_lt G.top).trans_le (mem_primes.mp hp).1.1)
  exact congrArg₂ (· * ·) (Z.weight_mul h n)
    ((Fixed.L_flags (chosen s a)).mul
      (fun r hr => G.top_coprime hp r (StageBins.subset s a hr)) n)

theorem R_eq (Z : Seed Q) (n : ℕ) :
    (G.family Z).R n = ∑ a, StageBins.prior s a * Fixed.A (chosen s a) n := by
  unfold Family.R
  refine sum_congr rfl fun a _ => congrArg (StageBins.prior s a * ·) ?_
  exact joint_extra Z s a (fun c => Fixed.U (chosen s a) c n)

/-- All mass hypotheses are consequences of the seed loss and the
reciprocal prime budget of the prefix slots. -/
theorem mass (Z : Seed Q) {u : Cut} {ε : ℝ}
    (hloss : I u 1 (fun _ n => Z.uncut n - Z.weight n) ≤ ε)
    (hbudget : Real.exp (StageBins.budget s) - 1 ≤ ε^2) : (G.family Z).Mass ε := by
  let : NeZero (3*K).factorial := ⟨(Nat.factorial_pos _).ne'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a z
    exact ((G.separate.fixed a).U_density (G.chosen_dvd a) z.2).integral
  · intro a
    exact (Z.weight_period.of_dvd G.seed_dvd).mul
      ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))
  · intro a
    have h := Haar.mean_mul (3*K).factorial G.seed_dvd (G.chosen_dvd a)
      (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
      (Fixed.L_dep (chosen s a))
    rw [((G.separate.fixed a).L_density (G.chosen_dvd a)).integral, mul_one] at h
    exact (Z.weight_mass G.seed_dvd hloss).trans_eq h.symm
  · simp only [G.R_eq Z]
    exact (G.separate.variance_A G.q_dvd).trans hbudget

end Scale

end Chowla.Prefix
