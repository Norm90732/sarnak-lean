module

public import Chowla.Raising.Restore

/-! # Combining the three errors in the raising estimate -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

private lemma restore_two {M G L : ℝ} {a b u v : ℂ} (hM : 0 ≤ M)
    (ha : ‖a - M * u‖ ≤ M * G) (hb : ‖b - M * v‖ ≤ M * G) (h : ‖u-v‖ ≤ L) :
    ‖a-b‖ ≤ M * (2*G+L) := by
  have h' : ‖M * u - M * v‖ ≤ M * L := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left h hM
  rw [norm_sub_rev] at hb
  exact (three_errors ha h' hb).trans_eq (by ring)

namespace Stage

variable {S : Stage} {W : Waves} {a c : Word} {r K δ D e E : ℝ} {f : S.Frame r}

/-- Price of one comparison after restoring the harmonic mass, including
the omitted lower diagonal. -/
def price (S : Stage) (K δ D e : ℝ) : ℝ :=
  512 * (2 * S.gridError K + localError K δ e (S.infoError D)) + 2 / S.P.card * (64 * K^2)

/-- Bounds relative to the norm of the constructed word. -/
structure Comparison (S : Stage) (a c : Word) (E : ℝ) : Prop where
  power : |size c ^ 2 - size (U S.P a) ^ 2| ≤ E
  adj : ‖ip a (U S.P c) - ((size c ^ 2 : ℝ) : ℂ)‖ ≤ E
  lower : size (U S.P c)^2 ≤ size c ^ 2 + E

lemma Comparison.combined (h : S.Comparison a c E) :
    |size c ^ 2 - size (U S.P a) ^ 2| +
    ‖ip a (U S.P c) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ +
    max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 5 * E := by
  have hp : ‖((size c ^ 2 : ℝ) : ℂ) - ((size (U S.P a) ^ 2 : ℝ) : ℂ)‖ ≤ E := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.power
  have ha := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h.adj hp)
  have he : 0 ≤ E := (abs_nonneg _).trans h.power
  have hm : max 0 (size (U S.P c) ^ 2 - size (U S.P a) ^ 2) ≤ 2 * E := by
    refine max_le (by positivity) ?_
    linarith [h.lower, (abs_le.mp h.power).2]
  linarith only [ha, hm, h.power]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

/-- The price is uniform in the support radius and the selected words. -/
lemma comparison (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e)
    (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    S.Comparison a T.result (S.price K δ D e) := by
  let L := localError K δ e (S.infoError D)
  have hl : 0 ≤ L := by unfold L localError; positivity
  have hg := f.grid_nonneg K
  have hm : S.total r * (2*S.gridError K + L) ≤ 512 * (2*S.gridError K + L) :=
    mul_le_mul_of_nonneg_right f.total_le (by positivity)
  have hd : 512 * (2*S.gridError K + L) ≤ S.price K δ D e :=
    le_add_of_nonneg_right (by positivity)
  constructor
  · have hn := restore_two f.total_pos.le (T.restore_power hK) (f.restore_off ha hb)
      (T.local_power hF hc hK hδ he hb)
    have hq := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (hn.trans hm) (f.off_error ha hb))
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hq
    exact hq
  · exact (restore_two f.total_pos.le (T.restore_adj hK hb) (T.restore_power hK)
      (T.local_adj hF hc hK hδ he)).trans (hm.trans hd)
  · have h₀ : ‖(0:ℂ) - S.total r * (0:ℂ)‖ ≤ S.total r * S.gridError K := by
      rw [mul_zero, sub_zero, norm_zero]
      exact mul_nonneg f.total_pos.le hg
    have hn := restore_two f.total_pos.le (T.restore_mark hK) h₀
      (show ‖T.marked - 0‖ ≤ L by rw [sub_zero]; exact T.local_mark hF hc hK hδ he)
    rw [sub_zero] at hn
    exact (f.lower_size_bound T.window.finite).trans (add_le_add le_rfl (hn.trans (hm.trans hd)))

end Rounded.Choice

/-- Finite raising with a given dictionary of rounded lower rows. -/
theorem Frame.raise_from_dictionary (f : S.Frame r) (hW : Relative W)
    (hK : 0 < K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (hD : 1 ≤ S.messageCap D)
    (hi : S.infoError (S.messageCap D) ≤ 1)
    (hnet : HullNet W S.h (2*K) δ D) (happ : Approximation W S.P S.N e)
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    ∃ c : Word, InWindow S.Y (r+2*S.ξ) c ∧ W.Aligned S.N (2*K) c ∧
      S.Comparison a c (S.price K δ (S.messageCap D) e) := by
  obtain ⟨R⟩ := f.rounded hW hcost hnet
  have hF := R.hypotheses hK.le hD hi
  obtain ⟨G,hG⟩ := hF.exists_conditioned
  obtain ⟨T⟩ := R.choose G hK happ
  exact ⟨T.result, T.window, T.aligned hW hK.le,
    T.comparison hF hG hK.le hδ he ha (hcost.bound f.length)⟩

end Stage
end Chowla.Raise

