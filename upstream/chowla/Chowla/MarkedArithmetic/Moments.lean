module

public import Chowla.MarkedArithmetic.Shared
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {A : ι → Finset ℕ} {P U H N L : ℝ}

abbrev rows (κ : Type) (A : ι → Finset ℕ) (i : κ × ι) := A i.2

def raw (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ w : Tuple (rows κ A),
    ∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)

omit [DecidableEq κ] in
def moment (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :=
  ∑ t ∈ range n, ∏ k, ρ A (a+t+z k)

omit [DecidableEq κ] in
lemma moment_nonneg (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    0 ≤ moment A z a n := sum_nonneg fun _t _ => prod_nonneg fun _k _ => ρ_nonneg .. 

omit [DecidableEq ι] [DecidableEq κ] in
lemma combined_rows (A : ι → Finset ℕ) :
    combined (rows κ A) = (combined A)^Fintype.card κ := by
  unfold combined rows
  rw [Fintype.prod_prod_type]
  simp

lemma moment_eq (A : ι → Finset ℕ) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n = (combined (rows κ A))⁻¹ * raw A z a n := by
  rw [moment,raw, sum_comm (s:=univ),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [← Equiv.sum_comp (flatten κ A),combined_rows]
  simp only [ρ,prod_mul_distrib,prod_const,card_univ,inv_pow,Equiv.symm_apply_apply]
  rw [Fintype.prod_sum]
  rfl

/-- Explicit finite moment bound. R is an upper bound for the number of
rows and K bounds the total number of slots. The final multiplier is 1/P
for the independent-density estimate and 1 for the unrestricted upper bound. -/
def budget (R K n : ℕ) (U H N L d : ℝ) : ℝ :=
  H^K * (N^K + n*d*(1+U+K+(R:ℝ)^2*(2*L))^K)

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
lemma Data.budget_nonneg (h : Data A P U H N) (R K n : ℕ) (hL : 0 ≤ L) {d : ℝ}
    (hd : 0 ≤ d) : 0 ≤ budget R K n U H N L d := by
  have hH := zero_le_one.trans h.hpos
  have hN := zero_le_one.trans h.npos
  have hU := h.upos
  unfold budget
  positivity

private lemma Data.cost_sum (h : Data A P U H N) {R K n : ℕ}
    (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L) {d : ℝ} (hd : 0 ≤ d)
    (B : Finset ℕ) (hb : (B.card:ℝ) ≤ (R:ℝ)^2*(2*L)) :
    (combined (rows κ A))⁻¹ *
      (∑ w : Tuple (rows κ A), (1 + n * (d * cost B (primes w)))) ≤
      budget R K n U H N L d := by
  have hm := h.matrix κ
  have hH := zero_le_one.trans h.hpos
  have hU := h.upos
  have hs : (combined (rows κ A))⁻¹ ≤ H^K :=
    hm.combined_inv_le.trans (pow_le_pow_right₀ h.hpos hK)
  have hn : (Fintype.card (Tuple (rows κ A)):ℝ) ≤ N^K :=
    hm.tuple_count.trans (pow_le_pow_right₀ h.npos hK)
  have he : U + (Fintype.card (κ × ι):ℝ) + B.card ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [hb,(Nat.cast_le.mpr hK : (Fintype.card (κ × ι):ℝ) ≤ K)]
  have hc : 1 ≤ 1 + U + K + (R:ℝ)^2*(2*L) := by
    linarith only [he,hU,Nat.cast_nonneg (Fintype.card (κ × ι)) (α:=ℝ),
      Nat.cast_nonneg B.card (α:=ℝ),hL,show (0:ℝ) ≤ (R:ℝ)^2*(2*L) by positivity,Nat.cast_nonneg K (α:=ℝ)]
  have hcost := (sum_cost B (rows κ A) hU hm.massLe).trans
    ((pow_le_pow_left₀ (by positivity) he _).trans (pow_le_pow_right₀ hc hK))
  apply mul_le_mul hs _ (sum_nonneg fun w _ =>
    add_nonneg zero_le_one (mul_nonneg (by positivity) (mul_nonneg hd (cost_nonneg ..))))
    (by positivity)
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,← mul_sum,← mul_sum,mul_assoc]
  exact add_le_add hn (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost hd)
    (by positivity))

/-- Arbitrary repeated shifts. -/
theorem Data.moment_upper (h : Data A P U H N) {R K : ℕ} (hK : Fintype.card (κ × ι) ≤ K)
    (hL : 0 ≤ L) (z : κ → ℤ) (a : ℤ) (n : ℕ) :
    moment A z a n ≤ budget R K n U H N L 1 := by
  rw [moment_eq]
  refine le_trans ?_ (h.cost_sum hK hL zero_le_one ∅ (by simp; positivity))
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (h.matrix κ).combined_pos.le)
  apply sum_le_sum
  intro w _
  rw [one_mul]
  apply h.event_upper _ _ _ _ (cost_nonneg _ _)
  intro x hx
  rw [Equiv.apply_symm_apply]
  exact cost_bound _ _ fun p hp => ((h.matrix κ).mem w hp).1

/-- Distinct shifts. Exact reciprocal product as main term, with a power
saving in the smallest label size. This allows arbitrarily many slots. -/
theorem Data.moment_distinct (h : Data A P U H N) {R K : ℕ}
    (hR : Fintype.card κ ≤ R) (hK : Fintype.card (κ × ι) ≤ K) (hL : 0 ≤ L)
    (z : κ → ℤ) (hz : Function.Injective z) (hz' : ∀ i j, ((z i-z j).natAbs:ℝ) ≤ Real.exp L)
    (a : ℤ) (n : ℕ) :
    |moment A z a n - n| ≤ budget R K n U H N L P⁻¹ := by
  have hp := zero_le_one.trans h.ppos
  have hb := (bad_card hL hz').trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hR) 2) (by positivity))
  let V := combined (rows κ A)
  have hv : 0 < V := (h.matrix κ).combined_pos
  have hc (m : ℕ) :
      (m:ℝ) = V⁻¹ * ∑ w : Tuple (rows κ A), m * (modulus w:ℝ)⁻¹ := by
    rw [← mul_sum,sum_reciprocal,mul_left_comm,inv_mul_cancel₀ hv.ne',mul_one]
  have he : moment A z a n - n = V⁻¹ * ∑ w : Tuple (rows κ A),
      ((∑ t ∈ range n, event (row ((flatten κ A).symm w)) z (a+t)) -
      n * (modulus w:ℝ)⁻¹) := by
    rw [sum_sub_distrib,mul_sub,← hc n,moment_eq]
    rfl
  rw [he,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le)]
  refine le_trans ?_ (h.cost_sum hK hL (inv_nonneg.mpr hp) (bad z) hb)
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hv.le)
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro w _
  simpa only [Equiv.apply_symm_apply] using!
    (h.event_distinct ((flatten κ A).symm w) z hz a n)

end Chowla.MarkedArithmetic
