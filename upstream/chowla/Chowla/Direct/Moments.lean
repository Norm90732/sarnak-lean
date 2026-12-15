module

public import Chowla.Direct.Padding

/-! # Controlling discarded entries by high moments

This comparison permits a large pointwise input in a direct test when
its values above the chosen truncation level have a small moment.
-/

@[expose] public section
set_option autoImplicit false
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Direct

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A moment bound without any supremum assumption. -/
theorem norm_gowersMoment_le_moment (s : ℕ) (v : G → ℂ) :
    ‖gowersMoment s v‖ ≤ 𝔼 x, ‖v x‖ ^ (2 ^ s) := by
  induction s generalizing v with
  | zero =>
    simp only [gowersMoment, pow_zero, pow_one]
    exact RCLike.norm_expect_le (K := ℂ)
  | succ s ih =>
    let a (x : G) := ‖v x‖ ^ (2 ^ s)
    have hstep (h : G) : (𝔼 x, a x * a (x + h)) ≤ 𝔼 x, a x ^ 2 := by
      have he : (𝔼 x, a (x + h) ^ 2) = 𝔼 x, a x ^ 2 :=
        Fintype.expect_equiv (Equiv.addRight h) _ _ (fun _ => rfl)
      have hcs := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ a (fun x => a (x + h))
      rw [he, ← pow_two] at hcs
      exact le_of_sq_le_sq hcs (Finset.expect_nonneg fun x _ => sq_nonneg (a x))
    calc
      _ ≤ 𝔼 h, ‖gowersMoment s (multiplicativeDerivative v h)‖ :=
        RCLike.norm_expect_le (K := ℂ)
      _ ≤ 𝔼 _h : G, 𝔼 x, a x ^ 2 := by
        apply Finset.expect_le_expect
        intro h _
        apply (ih _).trans
        simpa only [a, multiplicativeDerivative, norm_mul, norm_star, mul_pow] using hstep h
      _ = _ := by simp only [a, Fintype.expect_const, pow_succ (2 : ℕ) s, pow_mul]

theorem gowersNorm_pow_le_moment (s : ℕ) (v : G → ℂ) :
    gowersNorm (s + 1) v ^ (2 ^ (s + 1)) ≤ 𝔼 x, ‖v x‖ ^ (2 ^ (s + 1)) := by
  rw [gowersNorm_pow, ← norm_gowersMoment]
  exact norm_gowersMoment_le_moment _ v

/-- An embedding into a larger group preserves unnormalized moments. -/
theorem sum_imageExtension_norm_pow {A : Type*} [AddCommGroup A]
    [DecidableEq G] (φ : A →+ G) (Q : Finset A) (hφ : Set.InjOn φ (Q : Set A))
    (v : A → ℂ) {k : ℕ} (hk : k ≠ 0) :
    ∑ y, ‖imageExtension φ Q v y‖ ^ k = ∑ x ∈ Q, ‖v x‖ ^ k := by
  calc
    _ = ∑ y ∈ Q.image φ, ‖imageExtension φ Q v y‖ ^ k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro y _ hy
      rw [imageExtension_eq_zero v (by simpa using hy), norm_zero, zero_pow hk]
    _ = _ := by
      rw [Finset.sum_image hφ]
      exact Finset.sum_congr rfl fun x hx => by rw [imageExtension_apply hφ _ hx]

/-- Uniformly over all positive interval lengths, the normalized Gowers
norm is at most twice the normalized moment norm. -/
theorem finiteSupportGowersNorm_le_of_moment (s : ℕ) {M : ℕ} [NeZero M] (v : ℤ → ℂ)
    {η : ℝ} (hη : 0 ≤ η)
    (h : (𝔼 x ∈ Finset.Ico 0 (M : ℤ), ‖v x‖ ^ (2 ^ (s + 1))) ≤ η ^ (2 ^ (s + 1))) :
    finiteSupportGowersNorm (s + 1) (Finset.Ico 0 (M : ℤ)) v ≤ 2 * η := by
  let Q := Finset.Ico 0 (M : ℤ)
  let φ := integerCyclicMap (2 * M)
  let k := 2 ^ (s + 1)
  have hk : k ≠ 0 := pow_ne_zero _ (by decide)
  have hQ : Q.Nonempty :=
    ⟨0, Finset.mem_Ico.mpr ⟨le_rfl, by exact_mod_cast NeZero.pos M⟩⟩
  have hcard : Q.card = M := by simp [Q]
  have hφ : ReflectsPairSums φ (Q : Set ℤ) :=
    integerInterval_reflectsPairSums (2 * M) 0 M (by omega)
  have hp : (𝔼 y, ‖imageExtension φ Q v y‖ ^ k) ≤ η ^ k := by
    refine le_trans ?_ h
    rw [Fintype.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card,
      sum_imageExtension_norm_pow φ Q hφ.injOn v hk, ZMod.card]
    apply div_le_div_of_nonneg_left
    · exact Finset.sum_nonneg fun _ _ => by positivity
    · exact_mod_cast hQ.card_pos
    · exact_mod_cast hcard.trans_le (by omega : M ≤ 2 * M)
  have hg := le_of_pow_le_pow_left₀ hk hη
    ((gowersNorm_pow_le_moment s (imageExtension φ Q v)).trans hp)
  have hden := (density_mul_finiteSupportGowersNorm_le s φ Q hQ hφ v).trans hg
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hratio : (Q.card : ℝ) / Fintype.card (ZMod (2 * M)) = 1 / 2 := by
    rw [hcard, ZMod.card]
    push_cast
    field_simp
  rw [hratio] at hden
  change finiteSupportGowersNorm (s + 1) Q v ≤ 2 * η
  linarith

end Chowla.Direct
