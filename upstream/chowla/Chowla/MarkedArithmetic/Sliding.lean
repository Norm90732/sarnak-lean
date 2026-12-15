module

public import Chowla.MarkedArithmetic.Cube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

/-- Local moment on one translated test interval. -/
def power (M k : ℕ) (v : ℤ → ℂ) : ℝ :=
  𝔼 x ∈ Ico 0 (M:ℤ), ‖v x‖^k

def corr (M : ℕ) (v f : ℤ → ℂ) : ℝ :=
  ‖finiteCorrelation (Ico 0 (M:ℤ)) v f‖

lemma corr_le {M : ℕ} [NeZero M] (v f : ℤ → ℂ)
    (hf : ∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) {θ : ℝ} (hθ : 0 < θ) :
    corr M v f ≤ θ * power M 2 v + θ⁻¹ := by
  have hs : (Ico 0 (M:ℤ)).Nonempty :=
    ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  unfold corr power finiteCorrelation
  rw [mul_expect,← expect_const hs θ⁻¹,← expect_add_distrib]
  refine (RCLike.norm_expect_le (K:=ℂ)).trans ?_
  apply expect_le_expect
  intro x hx
  rw [norm_mul,norm_star]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hf x hx)).trans ?_
  apply le_of_mul_le_mul_left _ hθ
  rw [mul_add,mul_inv_cancel₀ hθ.ne']
  nlinarith only [sq_nonneg (θ*‖v x‖-1/2)]

lemma scalar_markov {x b y z θ t r w : ℝ} (k : ℕ)
    (hb : 0 ≤ b) (ht : 0 < t) (hr : 0 < r) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hw : 0 ≤ w) (hθ : 0 < θ) (h : x ≤ θ*w+θ⁻¹)
    (hdet : y ≤ t → b ≤ x → r ≤ z) :
    x ≤ b + θ*w + θ⁻¹ * (t⁻¹*y + (r^k)⁻¹*z^k) := by
  have ht' : 0 ≤ t⁻¹*y := by positivity
  have hr' : 0 ≤ (r^k)⁻¹*z^k := by positivity
  by_cases hbx : x ≤ b
  · exact hbx.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  have hone : 1 ≤ t⁻¹*y + (r^k)⁻¹*z^k := by
    by_cases hyt : y ≤ t
    · apply le_add_of_nonneg_of_le ht'
      rw [le_inv_mul_iff₀ (by positivity),mul_one]
      exact pow_le_pow_left₀ hr.le (hdet hyt (not_le.mp hbx).le) _
    · apply le_add_of_le_of_nonneg _ hr'
      rw [le_inv_mul_iff₀ ht,mul_one]
      exact (not_le.mp hyt).le
  exact h.trans (add_le_add (le_add_of_nonneg_left hb)
    (le_mul_of_one_le_right (by positivity) hone))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ} {M D s K n k : ℕ}

lemma power_nonneg (M k : ℕ) (f : ℤ → ℂ) : 0 ≤ power M k f :=
  expect_nonneg (fun _ _ => by positivity)

def inputCost (i n k : ℕ) (U H N : ℝ) :=
  budget k (k*i) n U H N 0 1 + n

lemma Data.power_sum (h : Data A P U H N) (M : ℕ) [NeZero M]
    (k n : ℕ) (a : ℤ) :
    (∑ t ∈ range n, power M k (v A (a+t))) ≤ inputCost (Fintype.card ι) n k U H N := by
  unfold power
  rw [← expect_sum_comm]
  apply expect_le ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast NeZero.pos M⟩⟩
  intro x hx
  simp only [v,Complex.norm_real,Real.norm_eq_abs,add_right_comm a _ x]
  exact h.centered_pow k n (a+x)

/-- Detector implication required at one sliding interval. -/
def Detected (s D M k : ℕ) [NeZero D] (b t r : ℝ) (w f : ℤ → ℂ) : Prop :=
  (∀ x ∈ Ico 0 (M:ℤ), ‖f x‖ ≤ 1) ∧
    (power M k w ≤ t → b ≤ corr M w f → r ≤ gowersNorm (s+1) (Direct.padded D M w))

def slideCost (s K i n D k : ℕ) (P U H N L b t r θ : ℝ) : ℝ :=
  n*b + θ*inputCost i n 2 U H N +
    θ⁻¹ * (t⁻¹*inputCost i n k U H N +
      (r^(2^(s+1)))⁻¹ * powerCost (s+1) K n D P U H N L)

variable [NeZero D] [NeZero M] {b t r θ : ℝ}

theorem Data.sliding (h : Data A P U H N) (hK : 2^(s+1)*Fintype.card ι ≤ K)
    (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L) (hb : 0 ≤ b) (ht : 0 < t)
    (hr : 0 < r) (hθ : 0 < θ) (a : ℤ) (f : ℕ → ℤ → ℂ)
    (hf : ∀ j ∈ range n, Detected s D M k b t r (v A (a+j)) (f j)) :
    (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤
      slideCost s K (Fintype.card ι) n D k P U H N L b t r θ := by
  have hv (j : ℕ) (hj : j ∈ range n) := scalar_markov (2^(s+1)) hb ht hr
    (power_nonneg M k (v A (a+j))) (gowersNorm_nonneg s (Direct.padded D M (v A (a+j))))
    (power_nonneg M 2 (v A (a+j))) hθ (corr_le _ _ (hf j hj).1 hθ) (hf j hj).2
  apply (sum_le_sum hv).trans
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (h.power_sum M 2 n a) hθ.le))
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left (h.power_sum M k n a) (by positivity))
        (mul_le_mul_of_nonneg_left (h.gowers_sum hK hL hM a n D) (by positivity)))
      (by positivity))

end Chowla.MarkedArithmetic
