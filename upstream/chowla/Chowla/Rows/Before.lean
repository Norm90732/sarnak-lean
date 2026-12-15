module

public import Chowla.Rows.Insert
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fitting the prime rows on the common public record -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (before otherMark)

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s
theorem decode_err (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ)
    (hp : p ∈ primes P) (Y : Obs) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) =
      err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) := by
  refine I_congr u k fun X n _ _ => expect_congr rfl fun v _ => ?_
  by_cases h : p ∣ n + v.val
  · simp only [s.decode_hit U z A X n hp v h]
  simp [out, rowWeight, Erase.mark, h]

include ha

theorem before_eq (U : β → Fin (P*H) → ℝ) (u : Cut) (T : ℕ) (hy : UnitBound Y) :
    before u T P H W (s.record z) (s.decode A U) Y =
    1 / (T*P:ℝ) * (𝔼 p ∈ primes P, err u (T*P*32) (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y)) := by
  have hd := s.decodes U z ha
  unfold before
  congr 1
  refine I_expect u (T*P*32) (primes P)
    (fun p X n => distance (out p W (otherMark P p)) n
      (s.decode A U (s.record z X n) p) (view (P*H) Y X n)) ?_
  intro p hp
  exact bdd_distance ((s.prime hp).out_bdd (s.other_aux hp))
    (a := fun X n => s.decode A U (s.record z X n) p)
    (fun _ _ _ => hd.bound _ _ hp _) (one_view hy _)

theorem prime_one_err (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) (hp : p ∈ primes P) :
    err u k (out p W (otherMark P p))
      (fun X n => s.decode A U (s.record z X n) p) (view (P*H) Y) ≤
    charge P k δ
      (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
      (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  rw [s.decode_err z U u k hp]
  have hp₁ := (mem_primes.mp hp).1.1
  have hp₂ : p ≤ 3*P := by have := (mem_primes.mp hp).1.2; omega
  have hW := (s.prime hp).full_bdd (s.V_aux hp) (s.other_aux hp)
  have hN := (s.prime hp).full_nonneg (s.V_aux hp) (s.other_aux hp)
  have hlo := one_select ha a
  have hv := one_view hy.bound H
  have h0 := add_nonneg (err_nonneg u l hW hN hlo hv)
    (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hy.nonneg))
  refine (s.prime_fit ha a z U hy hr hc hp
    (hkl.trans (Nat.mul_le_mul_right _ hp₁))
    ((Nat.mul_le_mul_right _ hp₂).trans hl)).trans ?_
  refine (charge_limit hp₂ h0 _ _).trans ?_
  exact charge_mono (add_le_add (err_mono u l hW s.lower_bdd hlo hv (s.lowerP p))
    le_rfl) le_rfl

include hu in
theorem before_raw {T : ℕ} (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (hl : 3*P*(T*128) ≤ F) :
    before u T P H W (s.record z) (s.decode A U) Y ≤
      (1/(T*P:ℝ)) * charge P (T*P*32) δ
        (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (charge P (T*P*32) δ
          (err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
          (err u (T*P*32) (upperW b W) (select U z) (view (P*H) Y))) := by
  have hkl : T*P*32 ≤ P*(T*128) := by
    rw [Nat.mul_comm T P, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [s.before_eq ha z U u T hy.bound]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let X := err u (T*128) (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ)
  let E (p) := 𝔼 c, err u (T*P*32) (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)
  refine le_trans (b := 𝔼 p ∈ primes P, charge P (T*P*32) δ X (E p)) ?_ ?_
  · exact expect_le_expect (fun _ hp => s.prime_one_err ha a z U hy hr hc hkl hl hp)
  rw [charge_avg _ s.band, expect_const s.band]
  exact charge_mono le_rfl (s.insert_prime ha hu a z hy hr hc hkl hl)

end Setting
end Chowla.Rows
