module

public import Chowla.Terminal.Bands
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rate bookkeeping for the scalar terminal estimate

The inverse bias T absorbs both period bounds. The polynomial graph
comparison is used at inverse density R = T^K, with losses A R^L.
One more rate exponent dominates all these fixed powers.
-/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Abelian
open Terminal MarkedGraph

variable {a b B C A T t : ℝ} {j r k K L : ℕ}

def price (A R : ℝ) (L : ℕ) := A/(1/R)^L

lemma price_eq (A R : ℝ) (L : ℕ) : price A R L = A * R^L := by
  rw [price,one_div,inv_pow,div_inv_eq_mul]

lemma price_large {R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    1 ≤ price A R L := by
  rw [price_eq]
  exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr)

lemma price_bound (hT : 900 < T) (ha : 1 ≤ A) (ha' : A ≤ T) (K L : ℕ) :
    let M := price A (T^K) L
    100*T*M*(1+8*(M*T^K)) < T^(2+2*(1+K*L)+K) := by
  let M := price A (T^K) L
  have ht : 1 ≤ T := by linarith
  have hm : 1 ≤ M := price_large ha (one_le_pow₀ ht)
  have h₁ : M ≤ T^(1+K*L) := by
    rw [show M = _ from price_eq A (T^K) L,← pow_mul,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h₂ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ ht (n := K))
  calc
    _ ≤ 100*T*M*(9*(M*T^K)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 900*T*M^2*T^K := by ring
    _ < T*T*M^2*T^K := by gcongr
    _ ≤ T*T*(T^(1+K*L))^2*T^K := by gcongr
    _ = _ := by
      conv_rhs => rw [pow_add,pow_add,mul_comm 2 (1+K*L),pow_mul]
      rw [sq T]

/-- All scalar hypotheses used after extracting the graph. -/
structure Room (D : Scene) (k s : ℕ) (T R M t : ℝ) : Prop where
  two : 2 ≤ T
  one : 1 ≤ R
  loss : 1 ≤ M
  card : 0 < D.U.card
  density : (D.U.card:ℝ)^(-t) ≤ 1/R
  scale : Scale D.X D.h D.Q
  enough : R ≤ width D.h D.Q
  long : (D.Q:ℝ)^5 * R ≤ 100 * D.h
  freq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s
  saving : 100*T*M*(1+8*(M*R)) < rate D.x s

theorem room_eventually (hb : 0 < b) (ht : 0 < t) (ha : 1 ≤ A)
    (hr : 0 < r) (k K L : ℕ) :
    ∀ᶠ D in scenes a b B C j,
      Room D k (max (r+1) (k+2)) (rate D.x r) ((rate D.x r)^K)
        (price A ((rate D.x r)^K) L) t := by
  let J := 2+2*(1+K*L)+K
  filter_upwards [scene_scale,(rate_tendsto hr).eventually_gt_atTop 900,
    (rate_tendsto hr).eventually_ge_atTop A,
    log_rad_tendsto.eventually_ge_atTop (J:ℝ),log_rad_tendsto.eventually_ge_atTop (K:ℝ),
    log_rad_tendsto.eventually_ge_atTop 1,rate_lt_Q hb (r+1),
    rate_card hb (r+1) ht,Q_five_rate hb (r+1)] with D hs hT₁ hT₂ hl hk hlog hq hc hlong
  let T := rate D.x r
  let R := T^K
  let M := price A R L
  have hT : 2 ≤ T := by change 900 < T at hT₁;linarith
  have hp : 1 ≤ T := by linarith
  have hR : 1 ≤ R := one_le_pow₀ hp
  have hM : 1 ≤ M := price_large ha hR
  have hR' : R ≤ rate D.x (r+1) := rate_nat_pow hk (zero_le_one.trans hlog) r
  have hu : 0 < D.U.card := by
    by_contra! hu'
    have hzero : D.U.card = 0 := Nat.eq_zero_of_le_zero hu'
    rw [hzero,Nat.cast_zero,Real.zero_rpow ht.ne'] at hc
    exact (rate_pos ..).not_ge hc
  have he : (D.U.card:ℝ)^(-t) ≤ 1/R := by
    rw [Real.rpow_neg (by positivity),one_div]
    exact inv_anti₀ (zero_lt_one.trans_le hR) (hR'.trans hc)
  have hh : (D.Q:ℝ)^5 * R ≤ D.h :=
    (mul_le_mul_of_nonneg_left hR' (by positivity)).trans hlong
  have hw : R ≤ width D.h D.Q := by
    rw [width,le_div_iff₀ hs.qpos,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.one (by decide : 5 ≠ 0))
      (zero_le_one.trans hR)).trans hh
  have hsmall : 100*T*M*(1+8*(M*R)) < rate D.x (r+1) :=
    (price_bound hT₁ ha hT₂ K L).trans_le (rate_nat_pow hl (zero_le_one.trans hlog) r)
  refine ⟨hT,hR,hM,hu,he,hs,hw,hh.trans ?_,?_,hsmall.trans_le
    (rate_mono hlog (le_max_left _ _))⟩
  · linarith [Nat.cast_nonneg (α := ℝ) D.h]
  · have hm : 8*(M*R) ≤ (D.X:ℝ) := by
      have hm₁ : 1 ≤ 100*T*M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hM
      have hm₂ : 8*(M*R) ≤ 100*T*M*(1+8*(M*R)) := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm₁)
      exact hm₂.trans ((hsmall.trans hq).le.trans hs.qx)
    have hx : 1 ≤ (D.X:ℝ) := by exact_mod_cast hs.xpos
    have hy : D.Y ≤ (D.X:ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num)
        (by exact_mod_cast hs.pos : (1:ℝ) ≤ D.h))
    have hy' : 0 < D.Y := hs.ypos
    rw [← mul_assoc]
    refine (mul_le_mul hm (pow_le_pow_left₀ hy'.le hy (k+1)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (le_max_right _ _)

end Chowla.Abelian

