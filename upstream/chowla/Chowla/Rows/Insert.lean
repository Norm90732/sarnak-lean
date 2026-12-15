module

public import Chowla.Rows.Fits
public import Chowla.Rows.MeanError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Inserting the top prime by averaging the composite rows -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

/-- The cost of one fitting operation, before time normalization. -/
def charge (P k : ℕ) (δ E₀ E₁ : ℝ) : ℝ :=
  32 * (18 * P * E₀ + E₁) + 138*k*δ

theorem charge_mono {P k : ℕ} {δ a b x y : ℝ} (ha : a ≤ b) (hx : x ≤ y) :
    charge P k δ a x ≤ charge P k δ b y :=
  add_le_add (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity)) hx) (by norm_num)) le_rfl

theorem charge_avg {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (P k : ℕ) (δ : ℝ)
    (a b : ι → ℝ) :
    (𝔼 i ∈ s, charge P k δ (a i) (b i)) =
      charge P k δ (𝔼 i ∈ s, a i) (𝔼 i ∈ s, b i) := by
  simp only [charge, expect_add_distrib, ← mul_expect, expect_const hs]

theorem charge_limit {P e k : ℕ} {x : ℝ} (he : e ≤ 3*P) (hx : 0 ≤ x) (δ y : ℝ) :
    32 * (6 * (e:ℝ) * x + y) + 138*k*δ ≤ charge P k δ x y := by
  have hh : (e:ℝ) ≤ 3*P := by exact_mod_cast he
  unfold charge
  linarith only [mul_le_mul_of_nonneg_right hh hx]

variable {J α β : Type*} [Fintype J] [DecidableEq J] [Fintype α] [Nonempty α]
variable {M P H m p k l F : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ D t τ : ℝ} {u : Cut} {Y : Obs}

namespace Setting
variable (s : Setting M P H m b W B R δ)
variable {A : α → Fin H → ℝ} {U : β → Fin (P*H) → ℝ}
variable (ha : ∀ a i, |A a i| ≤ 1) (hu : ∀ a i, |U a i| ≤ 1)
variable (a : ℕ → ℕ → α) (z : ℕ → ℕ → β)
include s

theorem lowerD_err (u : Cut) (l : ℕ) {a Y : Block H} (ha : One a) (hy : One Y) :
    (𝔼 c, err u l (full W (Fixed.U b c) (top P)) a Y) ≤ err u l (lowerW b W P) a Y := by
  have hh (c : Fixed.Choice b) (_ : c ∈ univ) :=
    (s.composite c).full_bdd (s.U_aux c) (s.top_aux c)
  have hm := bdd_expect univ (fun c _ n => full W (Fixed.U b c) (top P) n) hh
  rw [← err_avg u l (Ω := fun c => full W (Fixed.U b c) (top P)) (fun c => hh c (mem_univ c))
    ha hy]
  exact err_mono u l hm s.lower_bdd ha hy s.lowerD

theorem upperD_err (u : Cut) (k : ℕ) {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 c, err u k (trainD b W c) Y a) = err u k (upperW b W) a Y := by
  rw [← err_avg u k s.trainD_bdd hy ha, funext s.upperD, err_comm]

omit [DecidableEq J] in
theorem swapped_err (u : Cut) (k : ℕ) (c : Fixed.Choice b)
    {a Y : Block (P*H)} (ha : One a) (hy : One Y) :
    (𝔼 p ∈ primes P, err u k (trainP b W p c) Y a) ≤
      err u k (out (Fixed.d b c) W (top P)) a Y := by
  rw [← err_average_over u k (primes P) (Ω := fun p => trainP b W p c)
    (fun _ h => s.trainP_bdd h c) hy ha, funext (prime_swap (W := W) (P := P) c),
    err_comm u k _ Y a, (s.composite c).err_out (s.top_aux c) u k ha hy]
  exact le_add_of_nonneg_left <| err_nonneg u k (s.composite c).mark_bdd
    (s.composite c).mark_nonneg ha hy

include ha hu in
theorem insert_prime (hy : Fit u F Y τ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card (α × α)) + 18 ≤ t*H*δ)
    (hkl : k ≤ P*l) (hl : 3*P*l ≤ F) :
    (𝔼 p ∈ primes P, 𝔼 c, err u k (trainP b W p c) (view (P*H) Y) (s.Dblock A U z c)) ≤
      charge P k δ
        (err u l (lowerW b W P) (select A a) (view H Y) + maxWeight P B R * (4*τ))
        (err u k (upperW b W) (select U z) (view (P*H) Y)) := by
  let X (c : Fixed.Choice b) := err u l (full W (Fixed.U b c) (top P)) (select A a)
    (view H Y) + maxWeight P B R * (4*τ)
  let Z (c : Fixed.Choice b) := err u k (trainD b W c) (view (P*H) Y) (select U z)
  have hx (c) : 0 ≤ X c :=
    add_nonneg (err_nonneg u l ((s.composite c).full_bdd (s.U_aux c) (s.top_aux c))
      ((s.composite c).full_nonneg (s.U_aux c) (s.top_aux c))
      (one_select ha a) (one_view hy.bound H))
      (mul_nonneg s.cap_nonneg (mul_nonneg (by norm_num) hy.nonneg))
  rw [expect_comm]
  refine le_trans (b := 𝔼 c, charge P k δ (X c) (Z c)) ?_ ?_
  · refine expect_le_expect fun c _ => ?_
    refine (s.swapped_err u k c (s.one_D ha U z c) (one_view hy.bound _)).trans ?_
    refine (s.composite_fit ha hu a z hy hr hc c
      (hkl.trans (Nat.mul_le_mul_right _ (s.lo c)))
      ((Nat.mul_le_mul_right _ (s.hi c)).trans hl)).trans ?_
    exact charge_limit (s.hi c) (hx c) _ _
  rw [charge_avg univ univ_nonempty]
  unfold X Z
  rw [expect_add_distrib, Fintype.expect_const,
    s.upperD_err u k (one_select hu z) (one_view hy.bound _)]
  exact charge_mono (add_le_add (s.lowerD_err u l (one_select ha a)
    (one_view hy.bound _)) le_rfl) le_rfl

end Setting
end Chowla.Rows
