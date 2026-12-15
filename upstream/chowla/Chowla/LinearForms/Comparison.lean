module

public import Chowla.LinearForms.Field
public import Chowla.LinearForms.Phase

/-! # Two estimates for the sampled progression

The first estimate controls a change in the distinguished weight on p,
with the p and v windows normalized explicitly. The second controls a
field character of p by the norm of the starting function on v. A separate
estimate includes the case with no other shift.
-/

@[expose] public section
set_option autoImplicit false

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

section Normalization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Take the cutoff out of an expectation and retain its exact density. -/
theorem expect_restrict_mul (Q : Finset X) (f g : X → ℂ) :
    (𝔼 x, restrictTo Q f x * g x) =
      (Q.card : ℂ) / Fintype.card X * 𝔼 x ∈ Q, f x * g x := by
  have he (x : X) : restrictTo Q f x * g x = restrictTo Q (fun y => f y * g y) x := by
    by_cases hx : x ∈ Q <;> simp [restrictTo, hx]
  simp_rw [he]
  rw [expect_restrictTo, ← Finset.card_mul_expect, div_mul_eq_mul_div]

/-- Exact translation from two zero extensions to the normalized averages
    on their respective windows. Also holds when either window is empty. -/
theorem norm_restrict_two (S T : Finset X) (f b : X → ℂ) (F : X → X → ℂ) :
    ‖𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)‖ =
      (S.card : ℝ) / Fintype.card X * ((T.card : ℝ) / Fintype.card X) *
        ‖𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)‖ := by
  have he : (𝔼 p, 𝔼 v, restrictTo S f p * (restrictTo T b v * F p v)) =
      (S.card : ℂ) / Fintype.card X * ((T.card : ℂ) / Fintype.card X) *
        (𝔼 p ∈ S, 𝔼 v ∈ T, f p * (b v * F p v)) := by
    simp_rw [← Finset.mul_expect]
    rw [expect_restrict_mul, mul_assoc]
    congr 1
    rw [Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro p _
    rw [expect_restrict_mul, mul_left_comm]
  rw [he, norm_mul, norm_mul, norm_div, norm_div]
  simp only [Complex.norm_natCast]

end Normalization

section One

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The case of just the starting word, with any admissible linear twist. -/
theorem start_only_bound {s : ℕ} (hs : 2 ≤ s) {T : Finset G} {θ : G → ℂ}
    (hθ : IsFreimanPhase T θ) (f : G → ℂ) :
    (T.card : ℝ) / Fintype.card G * ‖𝔼 v ∈ T, θ v * f v‖ ≤
      restrictedGowersNorm s T f := by
  have h := norm_expect_le_gowersNorm (s - 1) (restrictTo T (fun v => θ v * f v))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ s), expect_restrictTo, ← Finset.card_mul_expect,
    norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, ← div_mul_eq_mul_div] at h
  exact h.trans ((gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f))

end One

section Prime

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

/-- Prime-weight comparison. There are k + 1 shifted functions, including b
    at the starting coordinate. The prime weight f may be unbounded. -/
theorem prime_window_bound {k : ℕ} (hk : 0 < k) (h : Fin k → R)
    {S : Finset R} (T : Finset R) {χ : R → ℂ} (hχ : IsFreimanPhase S χ)
    (f b : R → ℂ) (g : Fin k → R → ℂ)
    (hb : ∀ x ∈ T, ‖b x‖ ≤ 1) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (S.card : ℝ) / Fintype.card R * ((T.card : ℝ) / Fintype.card R) *
      ‖𝔼 p ∈ S, 𝔼 v ∈ T, (χ p * f p) * (b v * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm (k + 1) S f := by
  let H : Fin (k + 1) → R := Fin.cons 0 h
  let B : Fin (k + 1) → R → ℂ := Fin.cons (restrictTo T b) g
  have hB (i : Fin (k + 1)) (x : R) : ‖B i x‖ ≤ 1 := by
    cases i using Fin.cases with
    | zero =>
      change ‖restrictTo T b x‖ ≤ 1
      by_cases hx : x ∈ T
      · simpa only [restrictTo, ite_eq_left hx] using hb x hx
      · simp [restrictTo, hx]
    | succ i => exact hg i x
  have hprod (p v : R) : (∏ i, B i (v + H i * p)) =
      restrictTo T b v * ∏ i, g i (v + h i * p) := by
    rw [Fin.prod_univ_succ]
    simp only [B, H, Fin.cons_zero, Fin.cons_succ, zero_mul, add_zero]
  have hmain := progression_bound (Nat.succ_pos k) H
    (restrictTo S (fun p => χ p * f p)) B hB
  simp only [hprod] at hmain
  rw [norm_restrict_two S T _ _ (fun p v => ∏ i, g i (v + h i * p))] at hmain
  exact hmain.trans ((gowersNorm_le_restricted (Nat.succ_pos k) _ _).trans_eq
    (restrictedGowersNorm_mul_phase (by omega : 2 ≤ k + 1) hχ f))

end Prime

section Start

variable {K : Type*} [Field K] [Fintype K]

/-- Absorb the field character of p into the starting coordinate v and a
    single shifted coordinate v + hⱼ p. The distinguished starting function
    need not itself be bounded. -/
theorem character_start_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    (b : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    ‖𝔼 p, 𝔼 v, χ p * (b v * ∏ i, g i (v + h i * p))‖ ≤ gowersNorm s b := by
  let j : Fin k := ⟨0, hk⟩
  let C : K → ℂ := fun v => χ (-v / h j)
  let G : Fin k → K → ℂ := fun i x =>
    (if i = j then χ (x / h j) else 1) * g i x
  have hC (x y : K) : C (x + y) = C x * C y := by
    unfold C
    rw [neg_add, add_div, hχ]
  have hG (i : Fin k) (x : K) : ‖G i x‖ ≤ 1 := by
    unfold G
    rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) _).trans (hg i x)
    split <;> simp [hu]
  have hprod (p v : K) : (∏ i, G i (v + h i * p)) =
      χ ((v + h j * p) / h j) * ∏ i, g i (v + h i * p) := by
    unfold G
    rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq']
  have hfactor (p v : K) : C v * χ ((v + h j * p) / h j) = χ p := by
    unfold C
    rw [← hχ, ← add_div, neg_add_cancel_left, mul_comm, mul_div_cancel_right₀ _ (hn j)]
  have hpoint (p v : K) : C v * b v * (∏ i, G i (v + h i * p)) =
      χ p * (b v * ∏ i, g i (v + h i * p)) := by
    rw [hprod, ← hfactor p v]
    ring
  have H := (progression_start_bound hk 0 h (fun i => (hn i).symm)
    (fun v => C v * b v) G hG).trans (gowersNorm_mono hk hks _)
  simp only [zero_mul, add_zero, hpoint] at H
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hs
  exact H.trans_eq (gowersNorm_mul_character n C b hC (fun _ => hu _))

variable [DecidableEq K]

/-- Normalized starting-window estimate including a Freiman twist of the
    starting word and an arbitrary field character of p. -/
theorem character_window_bound {k s : ℕ} (hk : 0 < k) (hs : 2 ≤ s) (hks : k ≤ s)
    (h : Fin k → K) (hn : ∀ i, h i ≠ 0)
    (χ : K → ℂ) (hχ : ∀ x y, χ (x + y) = χ x * χ y) (hu : ∀ x, ‖χ x‖ = 1)
    {T : Finset K} {θ : K → ℂ} (hθ : IsFreimanPhase T θ)
    (f : K → ℂ) (g : Fin k → K → ℂ) (hg : ∀ i x, ‖g i x‖ ≤ 1) :
    (T.card : ℝ) / Fintype.card K *
      ‖𝔼 p, 𝔼 v ∈ T, χ p * ((θ v * f v) * ∏ i, g i (v + h i * p))‖ ≤
        restrictedGowersNorm s T f := by
  have he := norm_restrict_two Finset.univ T χ (fun v => θ v * f v)
    (fun p v => ∏ i, g i (v + h i * p))
  have hc : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hχ' : restrictTo Finset.univ χ = χ := by
    funext x
    simp [restrictTo]
  rw [hχ', Finset.card_univ, div_self hc, one_mul] at he
  rw [← he]
  refine (character_start_bound hk hs hks h hn χ hχ hu _ g hg).trans ?_
  exact (gowersNorm_le_restricted (by omega : 0 < s) _ _).trans_eq
    (restrictedGowersNorm_mul_phase hs hθ f)

end Start

end Chowla.LinearForms
