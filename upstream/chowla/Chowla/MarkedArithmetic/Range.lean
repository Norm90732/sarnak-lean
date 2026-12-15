module

public import Chowla.MarkedArithmetic.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real

/-- Small arithmetic parameters at r = log log log X. The location of the
averaging interval is unrestricted. Its integer length is n. -/
structure Range (i n : ℕ) (P U H N L r : ℝ) : Prop where
  large : 100 ≤ r
  slots : (i:ℝ) ≤ 2*r
  pmin : 1 ≤ P
  pmax : P ≤ exp (exp (4*r))
  umin : 0 ≤ U
  umax : U ≤ 2
  hmin : 1 ≤ H
  hmax : H ≤ exp (6*r)
  nmin : 1 ≤ N
  nmax : N ≤ exp (exp (4*r))
  lmin : 0 ≤ L
  lmax : L ≤ exp (4*r)
  wide : exp (exp (7*r)) ≤ n

variable {r U H L N P p : ℝ} {i T n : ℕ}

lemma exp_twice (hr : 100 ≤ r) : 2*r ≤ exp r := by
  have h := add_one_le_exp (r/2)
  have h0 : 0 < r := by linarith
  have hh := mul_le_mul h h (by positivity) (exp_pos _).le
  rw [← exp_add,add_halves] at hh
  nlinarith only [hh,hr]

lemma perSlot_bound (hr : 100 ≤ r) (hT : (T:ℝ) ≤ exp r) (hi : (i:ℝ) ≤ 2*r)
    (hu : U ≤ 2) (hh0 : 0 ≤ H) (hh : H ≤ exp (6*r))
    (hl : L ≤ exp (4*r)) :
    perSlot T i U H L ≤ exp (14*r) := by
  have hpos : 0 < r := by linarith
  have ht := mul_le_mul hT (hi.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  rw [← exp_add] at ht
  have h1 : (↑(T*i:ℕ):ℝ) ≤ exp (6*r) := by
    rw [Nat.cast_mul]
    exact ht.trans (exp_le_exp.mpr (by linarith only [hpos]))
  have h2 : (T:ℝ)^2 * L ≤ exp (6*r) := by
    rw [show 6*r=r+r+4*r by ring,exp_add,exp_add]
    apply le_trans (b := T^2*exp (4*r)) (mul_le_mul_of_nonneg_left hl (by positivity))
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) hT) (by positivity)
  have h3 := one_le_exp_iff.mpr (show 0 ≤ 6*r by positivity)
  have h4 : 6 ≤ exp (2*r) := by linarith only [add_one_le_exp (2*r),hr]
  have h5 : 1+U+(↑(T*i:ℕ):ℝ)+(T:ℝ)^2*(2*L) ≤ exp (8*r) := by
    rw [show 8*r=2*r+6*r by ring,exp_add]
    linarith only [h1,h2,h3,hu,mul_le_mul_of_nonneg_right h4 (exp_pos (6*r)).le]
  unfold perSlot
  rw [show 14*r=6*r+8*r by ring,exp_add]
  exact (mul_le_mul_of_nonneg_left h5 hh0).trans
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le)

lemma Range.rounding (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r) :
    P * (H*N)^(T*i) ≤ n := by
  have hr := w.large
  have hpos : 0 < r := by linarith
  have h4 : 6*r ≤ exp (4*r) := by
    have he := exp_twice (show 100 ≤ 4*r by linarith)
    linarith only [he,hpos]
  have hn := zero_le_one.trans w.nmin
  have hh := zero_le_one.trans w.hmin
  have h5 := mul_le_mul (w.hmax.trans (exp_le_exp.mpr h4)) w.nmax hn (exp_pos _).le
  rw [← exp_add] at h5
  have h6 := mul_le_mul hT (w.slots.trans (exp_twice hr)) (Nat.cast_nonneg i) (exp_pos _).le
  have h7 : exp (4*r) ≤ exp (6*r) := exp_le_exp.mpr (by linarith)
  have h8 := mul_le_mul_of_nonneg_right h6 (exp_pos (4*r)).le
  rw [← exp_add,← exp_add, show r+r+4*r=6*r by ring] at h8
  have h9 : 3 ≤ exp r := by linarith only [add_one_le_exp r,hr]
  have hw := mul_le_mul_of_nonneg_right h9 (exp_pos (6*r)).le
  rw [← exp_add,show r+6*r=7*r by ring] at hw
  apply le_trans _ w.wide
  apply (mul_le_mul w.pmax (pow_le_pow_left₀ (by positivity) h5 (T*i))
    (by positivity) (by positivity)).trans
  rw [← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_mul]
  linarith only [h7,h8,hw]

lemma Range.envelope (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    (hp : 64 ≤ p) (hi : 1792*r*i ≤ p) :
    Envelope T i n P U H N L p := by
  refine ⟨w.pmin,w.umin,w.hmin,w.nmin,w.lmin,w.rounding hT,?_,hp⟩
  have h := perSlot_bound w.large hT w.slots w.umax (zero_le_one.trans w.hmin) w.hmax w.lmax
  have hr0 : 0 ≤ perSlot T i U H L := by
    have := zero_le_one.trans w.hmin
    have := w.umin
    have := w.lmin
    unfold perSlot
    positivity
  apply (pow_le_pow_left₀ hr0 h _).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hi]

/-- The dependence on the number i of slots is linear in the exponent. -/
lemma Range.budget_le (w : Range i n P U H N L r) (hT : (T:ℝ) ≤ exp r)
    {d : ℝ} (hd : P⁻¹ ≤ d) :
    budget T (T*i) n U H N L d ≤
      2*n*d*exp (14*r*((i:ℝ)+1)*T) := by
  let p := 1792*r*((i:ℝ)+1)
  have hp : 64 ≤ p := by
    unfold p
    linarith only [w.large,mul_nonneg (show 0 ≤ r by linarith only [w.large])
      (Nat.cast_nonneg i)]
  have h' := w.envelope hT hp (by unfold p; linarith only [w.large])
  rw [show 14*r*((i:ℝ)+1)=p/128 by unfold p; ring]
  exact h'.raw le_rfl w.lmin le_rfl hd

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A : ι → Finset ℕ}

theorem Range.shifted (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (hz : Function.Injective z)
    (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L) (a : ℤ) :
    |moment A z a n - n| ≤
      2*n*P⁻¹*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  exact (h.moment_distinct le_rfl (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z hz hz' a n).trans
    (w.budget_le hκ le_rfl)

theorem Range.repeated (w : Range (Fintype.card ι) n P U H N L r)
    (h : Data A P U H N) (hκ : (Fintype.card κ:ℝ) ≤ exp r)
    (z : κ → ℤ) (a : ℤ) :
    moment A z a n ≤
      2*n*exp (14*r*((Fintype.card ι:ℝ)+1)*Fintype.card κ) := by
  have he := w.budget_le hκ (inv_le_one_of_one_le₀ w.pmin)
  rw [mul_one] at he
  exact (h.moment_upper (show Fintype.card (κ × ι) = Fintype.card κ * Fintype.card ι by rw [Fintype.card_prod]).le w.lmin z a n).trans he

end Chowla.MarkedArithmetic
