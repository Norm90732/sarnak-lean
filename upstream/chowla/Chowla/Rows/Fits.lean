module

public import Chowla.Rows.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The fitted composite and prime rows -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows
open Combine (otherMark)

variable {J α β : Type*} [Fintype J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s ha

theorem one_D (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) :
    One (s.Dblock A U z c) :=
  fun _ _ _ => lift_one ha (s.composite c).divisor (s.composite c).short _ _

include hu in
theorem train_composite (u : Cut) (k : ℕ) (hy : UnitBound Y) (c : Fixed.Choice b) :
    err u k (trainD b W c) (s.Dblock A U z c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) ≤
      8 * err u k (trainD b W c)
        (pull (s.composite c).divisor (s.composite c).short (select A a)) (view (P*H) Y) +
      8 * err u k (trainD b W c) (view (P*H) Y) (select U z) := by
  have h := train u k (β := Unit) (Ω := fun _ => trainD b W c)
    (W := trainD b W c) (Q := fun _ => select U z)
    (fun _ => s.trainD_bdd c) (fun _ => s.trainD_nonneg c)
    (fun _ => Fintype.expect_const _) (s.one_D ha U z c)
    (one_pull (s.composite c).divisor (s.composite c).short (one_select ha a))
    (fun _ => one_select hu z) (one_view hy (P*H))
  simp only [objective, Fintype.expect_const] at h
  exact h fun X n => s.Dbest U z A X n c (a X (origin (Fixed.d b c) n))

include hu in
theorem composite_fit (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ) (c : Fixed.Choice b)
    (hkl : k ≤ Fixed.d b c*l) (hl : Fixed.d b c*l ≤ F) :
    err u k (out (Fixed.d b c) W (top P)) (s.Dblock A U z c) (view (P*H) Y) ≤
      32 * (6 * (Fixed.d b c:ℝ) * (err u l (full W (Fixed.U b c) (top P))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        err u k (trainD b W c) (view (P*H) Y) (select U z)) + 138*k*δ :=
  (s.composite c).fit (s.U_aux c) (s.top_aux c) hr hc ha
    (fun X n => s.Dletter A U (s.record z X n) c) a hy hkl hl
    (s.fullD_mul c) s.cap_nonneg (s.fullD_bound c)
    (s.train_composite ha hu a z u k hy.bound c)

variable [DecidableEq J]

theorem one_P (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) :
    One (s.Pblock A U z hp) :=
  fun _ _ _ => lift_one ha (s.prime hp).divisor (s.prime hp).short _ _

theorem train_prime (U : β → Fin (P*H) → ℝ) (u : Cut) (k : ℕ) (hy : UnitBound Y)
    (hp : p ∈ primes P) :
    err u k (tilt p W (Fixed.V b)) (s.Pblock A U z hp)
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) ≤
      8 * err u k (tilt p W (Fixed.V b))
        (pull (s.prime hp).divisor (s.prime hp).short (select A a)) (view (P*H) Y) +
      8 * (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) := by
  refine train u k (s.trainP_bdd hp) (s.trainP_nonneg hp) (trainP_avg p)
    (s.one_P ha U z hp)
    (one_pull (s.prime hp).divisor (s.prime hp).short (one_select ha a))
    (s.one_D ha U z) (one_view hy (P*H)) ?_
  intro X n
  exact best_le (fun j => objective (trainP b W p) n (s.Dword A U (s.record z X n))
    (s.Pwords A hp j)) (a X (origin p n))

theorem prime_fit (U : β → Fin (P*H) → ℝ) (hy : Fit u F Y τ)
    (hr : Rate B R δ D t) (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hp : p ∈ primes P) (hkl : k ≤ p*l) (hl : p*l ≤ F) :
    err u k (out p W (otherMark P p)) (s.Pblock A U z hp) (view (P*H) Y) ≤
      32 * (6 * (p:ℝ) * (err u l (full W (Fixed.V b) (otherMark P p))
        (select A a) (view H Y) + maxWeight P B R * (4*τ)) +
        (𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c))) + 138*k*δ :=
  (s.prime hp).fit (s.V_aux hp) (s.other_aux hp) hr hc ha
    (fun X n => s.Pletter A U (s.record z X n) hp n) a hy hkl hl
    (s.fullP_mul hp) s.cap_nonneg (s.fullP_bound hp)
    (s.train_prime ha a z U u k hy.bound hp)

end Setting
end Chowla.Rows
