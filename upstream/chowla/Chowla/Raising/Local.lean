module

public import Chowla.Raising.Conditional

/-! # Applying the row estimates at uniform block weights -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- A common bound for the three normalized block errors. -/
def localError (K δ e ε : ℝ) : ℝ := 256 * (K*δ + K^2 * (e + Real.sqrt ε))

lemma testFactor_two : testFactor 2 ≤ 4 := by
  have h₁ : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold testFactor
  linarith

lemma pairFactor_two : pairFactor 2 + 2 ≤ 50 := by
  have h₁ : Real.sqrt (2*(9+2*3)) ≤ 6 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₂ : Real.sqrt (Real.sqrt (2*(9+2*3))) ≤ 3 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
  have h₃ : Real.sqrt (2*(9+2*3)*(2*2)) ≤ 11 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have h₄ : Real.sqrt (2*2) ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  unfold pairFactor
  linarith

lemma cav_distance {I : Type*} [Fintype I] {w : I → ℝ} {a b : I → ℂ} {T : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (h : ∀ i, ‖a i - b i‖ ≤ T) :
    ‖cav w a - cav w b‖ ≤ T := by
  rw [← cav_sub]
  exact norm_cav_le hw hw1 h

lemma three_errors {a b c d : ℂ} {E F G : ℝ}
    (h₁ : ‖a-b‖ ≤ E) (h₂ : ‖b-c‖ ≤ F) (h₃ : ‖c-d‖ ≤ G) :
    ‖a-d‖ ≤ E+F+G :=
  (norm_sub_le_norm_sub_add_norm_sub a c d).trans
    (add_le_add ((norm_sub_le_norm_sub_add_norm_sub a b c).trans (add_le_add h₁ h₂)) h₃)

namespace Stage.Rounded.Choice

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} {R : Rounded f W a K δ D}
  {J : Type*} [DecidableEq J] {G : S.Sample r → J}

lemma mean_bound (hc : R.experiment.Conditioned G) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.C G x v‖ ≤ 2*K :=
  norm_cav_le S.w_nonneg f.weight_sum (fun i => hc.row_bound i x v)

variable (T : R.Choice G e)

/-- Three averages before the common harmonic mass is restored. -/
def power : ℂ := cav (S.prob r) fun x => (energy (T.Z x) : ℂ)

def adj : ℂ := cav (S.prob r) fun x => pair (S.tile (transport S.P a) x) (T.Z x)

def marked : ℂ := cav (S.prob r) fun x => pair (R.experiment.ν x - 1) (T.Zsq x)

lemma local_power (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖T.power - S.localOff r a‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.power - (avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ)‖ ≤
      2 * (2*K*e * (2*K)) := by
    rw [← cav_ofReal]
    exact cav_distance f.prob_nonneg f.prob_sum fun x =>
      energy_distance f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
        (T.error x) (T.Z_bound hK x) (mean_bound hc x)
  have h₂ := hc.energy_bound
  rw [R.epsilon] at h₂
  change ‖(avg (S.prob r) (fun x => energy (R.experiment.C G x)) : ℂ) - R.experiment.off‖ ≤
    (2*K)^2 * ((pairFactor 2 + 2) * Real.sqrt (S.infoError D)) at h₂
  refine (three_errors h₁ h₂ (R.pair_round hF hδ hK ha)).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right pairFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg (2*K))
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_adj (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.adj - T.power‖ ≤ localError K δ e (S.infoError D) := by
  have h₁ : ‖T.adj - cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x))‖ ≤
      3 * (δ*(2*K)) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_sub]
    exact R.test_round hδ (by positivity : 0 ≤ 2*K) x (T.Z_bound hK x)
  have h₂ := hc.test T.Z (2*K) (by positivity) (T.Z_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Z_eq))
  simp only [pair_sub, cav_sub, R.epsilon] at h₂
  change ‖cav (S.prob r) (fun x => pair (R.experiment.B x) (T.Z x)) -
    cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x))‖ ≤
      3 * (2*K * (2*K)) * (testFactor 2 * Real.sqrt (S.infoError D)) at h₂
  have h₃ : ‖cav (S.prob r) (fun x => pair (R.experiment.C G x) (T.Z x)) - T.power‖ ≤
      2*K*e * (2*K) := by
    rw [norm_sub_rev]
    refine cav_distance f.prob_nonneg f.prob_sum fun x => ?_
    rw [← pair_self]
    exact pair_distance_left f.Npos (by positivity : 0 ≤ 2*K*e) (by positivity : 0 ≤ 2*K)
      (T.error x) (T.Z_bound hK x)
  refine (three_errors h₁ h₂ h₃).trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

lemma local_mark (hF : R.experiment.Hyp) (hc : R.experiment.Conditioned G)
    (hK : 0 ≤ K) (hδ : 0 ≤ δ) (he : 0 ≤ e) :
    ‖T.marked‖ ≤ localError K δ e (S.infoError D) := by
  have hm := hc.mark T.Zsq ((2*K)^2) (sq_nonneg _) (T.Zsq_bound hK)
    (hF.entropy_of_label_test (fun _ _ => T.Zsq_eq))
  rw [R.epsilon] at hm
  change ‖T.marked‖ ≤ 3 * (2*K)^2 * (testFactor 2 * Real.sqrt (S.infoError D)) at hm
  refine hm.trans ?_
  unfold localError
  have hfac := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right testFactor_two
    (Real.sqrt_nonneg (S.infoError D))) (sq_nonneg K)
  linarith only [hfac, mul_nonneg hK hδ, mul_nonneg (sq_nonneg K) he,
    mul_nonneg (sq_nonneg K) (Real.sqrt_nonneg (S.infoError D))]

end Stage.Rounded.Choice
end Chowla.Raise

