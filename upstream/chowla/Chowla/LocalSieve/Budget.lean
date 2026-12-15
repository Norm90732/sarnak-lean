module

public import Chowla.LocalSieve.Trajectory
public import Chowla.Sieve.PrimeCount
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exceptional fraction in terms of the original lengths

The prime count is supplied by the elementary dyadic lower bound.
All constants and numerical size hypotheses are explicit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {P N Q J H H₀ C : ℕ} {T : ℝ}

private theorem card_pos (hP : 200^4 ≤ P) : (0 : ℝ) < (primes P).card := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hc := Sieve.prime_count hP
  by_contra! h
  have he := le_antisymm h (Nat.cast_nonneg _)
  rw [he, mul_zero] at hc
  exact hp.not_ge hc

/-- The large sieve contribution per cell has order
log P / P + log P / H before thresholding. -/
theorem cost_bound (hP : 200^4 ≤ P) (hH : 0 < H) (hT : 0 < T) :
    cost P (P*H) (T⁻¹/2) ≤
      8192*T^2 * (Real.log P / P + Real.log P / H) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hh : (0 : ℝ) < H := by exact_mod_cast hH
  have hc := card_pos hP
  have h₁ : 1/((primes P).card : ℝ) ≤ 8*Real.log P/P := by
    rw [div_le_div_iff₀ hc hp, one_mul]
    exact Sieve.prime_count hP
  have h₂ : (0:ℝ) ≤ Real.log P :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega))
  calc
    _ = ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (1/((primes P).card : ℝ)) := by
      rw [cost, Nat.cast_mul]
      field_simp
      ring
    _ ≤ ((512 + 1024 * ((P : ℝ)/H)) * T^2) * (8*Real.log P/P) :=
      mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [mul_nonneg hh.le h₂]

theorem price_bound (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) (Q J C : ℕ) :
    price P (P*H) Q J C (T⁻¹/2) ≤
      16384 * (Q : ℝ)^2 * J * C * T^2 * Real.log P / H₀ := by
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  have h₀' : (0:ℝ) < H₀ := by exact_mod_cast h₀
  have h₁ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hp)
  have h₂ := div_le_div_of_nonneg_left hl h₀' (Nat.cast_le.mpr hh)
  have hc := (cost_bound hP (h₀.trans_le hh) hT).trans
    (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity))
  unfold price
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc (by positivity : (0:ℝ) ≤ C * ((J:ℝ)*Q)))
      (Nat.cast_nonneg Q)).trans_eq (by ring)

theorem price_small (hP : 200^4 ≤ P) (h₀ : 0 < H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hT : 0 < T) {C' : ℝ} (hC : (C : ℝ) ≤ C')
    (hs : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀) :
    price P (P*H) Q J C (T⁻¹/2) ≤ T⁻¹ := by
  apply (price_bound hP h₀ hp hh hT Q J C).trans
  rw [← one_div, div_le_div_iff₀ (by positivity) hT, one_mul]
  have hl := Real.log_nonneg (by exact_mod_cast (show 1 ≤ P by omega) : (1:ℝ) ≤ P)
  apply le_trans _ hs
  rw [mul_right_comm _ (Real.log P), mul_assoc _ (T^2) T, ← pow_succ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by positivity))
      (by positivity)) hl

/-- Sufficient numerical room when the trajectory has at most C cells
of diameter 1/(4QT). -/
def Room (P H₀ Q : ℕ) (C T : ℝ) : Prop :=
  524288 * (Q : ℝ)^3 * C * T^4 * Real.log P ≤ H₀

private theorem mesh_room (hP : 200^4 ≤ P) (hQ : 1 ≤ Q) (hT : 1 ≤ T)
    {C' : ℝ} (hC : 1 ≤ C') (hs : Room P H₀ Q C' T) :
    let J := ⌈20*(Q : ℝ)*T⌉₊
    J ≤ H₀ ∧ 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have hq : (1:ℝ) ≤ Q := by exact_mod_cast hQ
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc : 0 < C' := zero_lt_one.trans_le hC
  have hl : 1 ≤ Real.log P := by
    apply (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < P by omega))).mpr
    exact Real.exp_one_lt_three.le.trans (by exact_mod_cast (show 3 ≤ P by omega))
  have hu : (J : ℝ) ≤ 32*Q*T := by
    have hu' : (J : ℝ) < 20*Q*T+1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [hu',one_le_mul_of_one_le_of_one_le hq hT]
  have he : 16384 * (Q : ℝ)^2 * J * C' * T^3 * Real.log P ≤ H₀ := by
    apply le_trans _ hs
    calc
      _ ≤ 16384 * (Q : ℝ)^2 * (32*Q*T) * C' * T^3 * Real.log P :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
            hc.le) (by positivity)) (zero_le_one.trans hl)
      _ = _ := by ring
  have h₁ : 1 ≤ 16384 * (Q : ℝ)^2 * C' * T^3 * Real.log P :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)) hC)
      (one_le_pow₀ hT)) hl
  have hj : (J : ℝ) ≤ H₀ := by
    linarith only [he,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg J)]
  exact ⟨Nat.cast_le.mp hj,he⟩

/-- The comparison statement for all admissible tests on a fixed path. -/
def Uniform {X : Type*} (P N Q : ℕ) (T : ℝ) (d : X → X → ℝ) (traj : ℕ → X) : Prop :=
  ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ T⁻¹ ∧
    ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
      (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
        (𝔼 n ∈ range N, (F n (traj n)).re) + T⁻¹

theorem uniform_of_cover {X ι : Type*} [Fintype ι] {d : X → X → ℝ} {traj : ℕ → X}
    {y : ℕ → ι} {C' : ℝ} (hP : 200^4 ≤ P) (h₀ : 2 ≤ H₀) (hp : H₀ ≤ P) (hh : H₀ ≤ H)
    (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hC : (Fintype.card ι : ℝ) ≤ C')
    (hs : Room P H₀ Q C' T)
    (cov : Cover (P*H) d traj y (1/(4*(Q : ℝ)*T))) :
    Uniform P (P*H) Q T d traj := by
  let J := ⌈20*(Q : ℝ)*T⌉₊
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hq : 0 < Q := hQ
  have hj : 0 < J := Nat.ceil_pos.mpr (by positivity)
  have hC₀ : 1 ≤ C' := by
    have : Nonempty ι := ⟨y 0⟩
    exact le_trans (by exact_mod_cast (show 1 ≤ Fintype.card ι from Fintype.card_pos)) hC
  obtain ⟨hJ,hb⟩ := mesh_room hP hQ hT hC₀ hs
  have h₁ : 2*P ≤ P*H := (mul_comm _ _).le.trans (Nat.mul_le_mul_left _ (h₀.trans hh))
  have h₂ : J ≤ P*H := hJ.trans (hp.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans h₁))
  have hmesh : 20*(Q : ℝ) ≤ T⁻¹*J := by
    rw [inv_mul_eq_div, le_div_iff₀ ht]
    exact Nat.le_ceil _
  exact zero_kernel h₁ (inv_pos.mpr ht) hj h₂ hmesh (by positivity)
    (by field_simp; exact le_rfl) cov (price_small hP (by omega) hp hh ht hC hb)

end Chowla.LocalSieve
