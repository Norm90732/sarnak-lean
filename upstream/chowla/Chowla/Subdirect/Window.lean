module

public import Chowla.Subdirect.Polynomial
public import Chowla.Subdirect.Samples

/-! # Bounds on a shifted cofactor window -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Real Finset
open Chowla.PrimeTwist.Spectrum
namespace Chowla.Subdirect

variable {r Q H K : ℝ} {s d b m q u h : ℕ}

/-- The comparison center is less than one cofactor length from the
    origin used in the factorization. -/
theorem shifted_near (hQ : 0 < Q) (hq : Q ≤ q) (hb : u ≤ q*b) (hb' : q*b < u+h)
    {t : ℝ} (ht : |t-(u:ℝ)/q| ≤ (h:ℝ)/Q) :
    |t-b| ≤ 2*((h:ℝ)/Q) := by
  have hq' := hQ.trans_le hq
  have h₁ : (u:ℝ)/q ≤ b := (div_le_iff₀ hq').mpr (by rw [mul_comm]; exact_mod_cast hb)
  have h₂ : (b:ℝ) ≤ (u:ℝ)/q + h/q := by
    rw [← add_div, le_div_iff₀ hq',mul_comm]
    exact_mod_cast hb'.le
  have h₃ := div_le_div_of_nonneg_left (Nat.cast_nonneg h) hQ hq
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1],by linarith [(abs_le.mp ht).2]⟩

theorem shifted_value_bound {v : ℕ → ℝ} (_hH : 0 < H) (hK : 0 ≤ K)
    (hv : ∀ n, |v n| * H^n ≤ K) {z : ℝ} (hz : |z| ≤ 2*H) :
    |coeffEval s v z| ≤ ((s:ℝ)+1) * (K * 2^s) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (s+1), K * 2^s := by
      refine sum_le_sum fun n hn => ?_
      rw [abs_mul, abs_pow]
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hz n)
        (abs_nonneg _)).trans ?_
      rw [mul_pow,mul_comm ((2:ℝ)^n),← mul_assoc]
      exact mul_le_mul (hv n) (pow_le_pow_right₀ (by norm_num)
        (Nat.le_of_lt_succ (mem_range.mp hn))) (by positivity) hK
    _ = _ := by simp

def slowCost (d : ℕ) (r : ℝ) := (d:ℝ) * (exp r * exp ((r+2)^106))
def windowCost (s d : ℕ) (r : ℝ) :=
  ((s:ℝ)+1) * (slowCost d r * 2^s)

theorem slowCost_nonneg (d : ℕ) (r : ℝ) : 0 ≤ slowCost d r := by
  unfold slowCost
  positivity

theorem windowCost_nonneg (s d : ℕ) (r : ℝ) : 0 ≤ windowCost s d r := by
  unfold windowCost slowCost
  positivity

def cap (r : ℝ) (a : ℕ) := exp ((r+2)^a)

theorem cap_mono (hr : 0 ≤ r) {a c : ℕ} (hac : a ≤ c) : cap r a ≤ cap r c :=
  exp_le_exp.mpr (pow_le_pow_right₀ (by linarith) hac)

theorem cap_small (hr : 0 ≤ r) {a : ℕ} (ha : 1 ≤ a) : exp r ≤ cap r a :=
  exp_le_exp.mpr ((show r ≤ r+2 by linarith).trans (poly_ge hr ha))

theorem cap_two (hr : 0 ≤ r) (a : ℕ) : 2 ≤ cap r a :=
  (show (2:ℝ) ≤ (r+2)^a + 1 by
    linarith [one_le_pow₀ (show 1 ≤ r+2 by linarith) (n := a)]).trans (add_one_le_exp _)

theorem cap_mul (hr : 0 ≤ r) {a : ℕ} {x y : ℝ} (hy₀ : 0 ≤ y)
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x*y ≤ cap r (a+1) := by
  apply (mul_le_mul hx hy hy₀ (exp_pos _).le).trans
  unfold cap
  rw [← exp_add,exp_le_exp,pow_succ]
  have ht : 0 ≤ (r+2)^a := by positivity
  nlinarith [mul_nonneg ht hr]

theorem cap_add (hr : 0 ≤ r) {a : ℕ} {x y : ℝ}
    (hx : x ≤ cap r a) (hy : y ≤ cap r a) : x+y ≤ cap r (a+1) :=
  (add_le_add hx hy).trans ((two_mul _).symm.le.trans
    (cap_mul hr (exp_pos _).le (cap_two hr a) le_rfl))

theorem window_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r) :
    windowCost s d r ≤ cap r 110 := by
  have h := add_one_le_exp r
  have h₂ : (2:ℝ)^s ≤ exp r := by
    apply (pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ))
      (by linarith [add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ exp 1) s).trans
    rw [← exp_nat_mul,mul_one]
    exact exp_le_exp.mpr hs
  have hw : slowCost d r ≤ cap r 108 :=
    cap_mul hr (by positivity : 0 ≤ exp r * exp ((r+2)^106))
      ((show (d:ℝ) ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 107)))
      (cap_mul hr (exp_pos _).le (cap_small hr (by decide : 1 ≤ 106)) le_rfl)
  exact cap_mul hr (mul_nonneg (slowCost_nonneg _ _) (by positivity))
    ((show (s:ℝ)+1 ≤ exp r by linarith).trans (cap_small hr (by decide : 1 ≤ 109)))
    (cap_mul hr (by positivity) hw (h₂.trans (cap_small hr (by decide : 1 ≤ 108))))

theorem final_bound (hr : 0 ≤ r) (hs : (s:ℝ) ≤ r) (hd : (d:ℝ) ≤ r)
    {k : ℕ} (hk : k ≤ d) :
    2*windowCost s d r + (Fintype.card (Fin k):ℝ)^2 * exp ((r+2)^101) *
      (windowCost s d r)^2 ≤ exp ((r+2)^120) := by
  have hK := window_bound hr hs hd
  have hk' : (Fintype.card (Fin k):ℝ) ≤ cap r 110 := by
    rw [Fintype.card_fin]
    have h₁ := (Nat.cast_le.mpr hk).trans hd
    exact (show (k:ℝ) ≤ exp r by linarith [add_one_le_exp r]).trans
      (cap_small hr (by decide))
  rw [pow_two,pow_two]
  have hx := cap_mul hr (windowCost_nonneg _ _ _) (cap_two hr _) hK
  have h₁ := cap_mul hr (by positivity) hk' hk'
  have h₂ := cap_mul hr (windowCost_nonneg _ _ _) hK hK
  have h₃ := cap_mul hr (exp_pos _).le h₁ (cap_mono hr (by decide : 101 ≤ 111))
  have h₄ := cap_mul hr (mul_nonneg (windowCost_nonneg _ _ _) (windowCost_nonneg _ _ _)) h₃
    (h₂.trans (cap_mono hr (by decide : 111 ≤ 112)))
  exact (cap_add hr (hx.trans (cap_mono hr (by decide : 111 ≤ 113))) h₄).trans
    (cap_mono hr (by decide : 114 ≤ 120))

theorem denom_bound (hr : 0 ≤ r) {D : ℕ}
    (hm : (m:ℝ) ≤ exp r) (hD : (D:ℝ) ≤ exp ((r+2)^109)) :
    (((m*D)^2 : ℕ):ℝ) ≤ exp ((r+2)^120) := by
  push_cast
  rw [pow_two]
  have ht := cap_mul hr (Nat.cast_nonneg D) (hm.trans
    (cap_small hr (by decide : 1 ≤ 109))) hD
  exact (cap_mul hr (by positivity) ht ht).trans (cap_mono hr (by decide : 111 ≤ 120))

end Chowla.Subdirect
