module

public import Chowla.Entropy.Information

/-! # A common label chosen before the test word

This is the variational information estimate in Appendix A.4. We minimize over
a fixed finite alphabet which can encode every partition of the sample space
by its fibres. Consequently the same minimizer works for every later test.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R S I : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq S]
  [Fintype I] {M : I → Type*} [∀ i, DecidableEq (M i)]

/-- A finite alphabet large enough to encode every partition of Ω. -/
abbrev Label (Ω : Type*) := Ω → Bool

/-- Encode a partition by the indicator functions of its fibres. -/
def encode (G : Ω → R) (x : Ω) : Label Ω := fun y => decide (G y = G x)

omit [Fintype Ω] in
@[simp]
lemma encode_eq_iff {G : Ω → R} {x y : Ω} : encode G x = encode G y ↔ G x = G y := by
  constructor
  · intro h
    have hx := congrFun h x
    simpa [encode] using hx
  · intro h
    unfold encode
    simp [h]

/-- Residual uncertainty in the labels, penalized by the entropy revealed. -/
def labelPotential (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : ℝ :=
  (∑ i, w i * ent p G (Y i)) + θ * entropy p G

/-- Global minimality among encodings. The next lemma removes the restriction
on the alphabet of the comparison label. -/
def IsMinLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) (G : Ω → R) : Prop :=
  ∀ H : Ω → Label Ω, labelPotential p Y w θ G ≤ labelPotential p Y w θ H

variable {p : Ω → ℝ} {Y : ∀ i, Ω → M i} {w : I → ℝ} {θ D : ℝ} {G : Ω → R}

/-- Existence does not require a bound on the number of possible test words. -/
theorem exists_minLabel (p : Ω → ℝ) (Y : ∀ i, Ω → M i) (w : I → ℝ) (θ : ℝ) :
    ∃ G : Ω → Label Ω, IsMinLabel p Y w θ G := by
  classical
  obtain ⟨G, _, hG⟩ := Finset.exists_min_image (univ : Finset (Ω → Label Ω))
    (labelPotential p Y w θ) univ_nonempty
  exact ⟨G, fun H => hG H (mem_univ _)⟩

lemma IsMinLabel.le (hG : IsMinLabel p Y w θ G) (H : Ω → S) :
    labelPotential p Y w θ G ≤ labelPotential p Y w θ H := by
  refine (hG (encode H)).trans_eq ?_
  unfold labelPotential
  rw [entropy_congr (A := encode H) (B := H) (fun _ _ => encode_eq_iff)]
  congr 1
  exact sum_congr rfl fun i _ => congrArg (w i * ·)
    (ent_congr_partition (G := encode H) (G' := H) (fun _ _ => encode_eq_iff))

lemma IsMinLabel.entropy_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hY : ∀ i, entropy p (Y i) ≤ D) :
    θ * entropy p G ≤ D := by
  have h := hG.le (fun _ => ())
  have h0 : entropy p (fun _ => ()) = 0 := ent_const hp ()
  unfold labelPotential at h
  rw [h0, mul_zero, add_zero] at h
  refine (le_add_of_nonneg_left (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (ent_nonneg hp))).trans (h.trans ?_)
  calc
    _ ≤ ∑ i, w i * D := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hY i) (hw i)
    _ = D := by rw [← sum_mul, hw1, one_mul]

/-- The same label controls the information gained by every extra test. -/
lemma IsMinLabel.cmi_bound (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (Z : Ω → S) :
    ∑ i, w i * cmi p G (Y i) Z ≤ θ * ent p G Z := by
  have h := hG.le (joint G Z)
  unfold labelPotential at h
  rw [entropy_joint hp, mul_add] at h
  simp only [cmi, mul_sub, sum_sub_distrib]
  linarith

/-- Off-diagonal terms may subsequently be dropped by nonnegativity. -/
lemma IsMinLabel.pair_bound [∀ i, Fintype (M i)]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1) (hθ : 0 ≤ θ)
    (hY : ∀ i, entropy p (Y i) ≤ D) :
    (∑ j, w j * ∑ i, w i * cmi p G (Y i) (Y j)) ≤ θ * D := by
  calc
    _ ≤ ∑ j, w j * (θ * D) := by
      refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j)
      exact (hG.cmi_bound hp (Y j)).trans (mul_le_mul_of_nonneg_left
        ((ent_le_entropy hp).trans (hY j)) hθ)
    _ = _ := by rw [← sum_mul, hw1, one_mul]

/-- Squared ℓ¹ cost of replacing each actual pair of messages by conditional
independent samples. The statement is uniform over later test alphabets. -/
lemma IsMinLabel.pinsker_bound [∀ i, Fintype (M i)] [Fintype S]
    (hG : IsMinLabel p Y w θ G) (hp : ∀ x, 0 ≤ p x)
    (hw : ∀ i, 0 ≤ w i) (hθ : 0 ≤ θ)
    {Z : Ω → S} (hZ : ent p G Z ≤ D) :
    (∑ i, w i * ∑ x, p x * (∑ mz, |prob p G (joint (Y i) Z) x mz -
      productLaw (prob p G (Y i) x) (prob p G Z x) mz|)^2) ≤ 2 * (θ * D) := by
  calc
    _ ≤ ∑ i, w i * (2 * cmi p G (Y i) Z) := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (conditional_pinsker hp) (hw i)
    _ = 2 * ∑ i, w i * cmi p G (Y i) Z := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((hG.cmi_bound hp Z).trans (mul_le_mul_of_nonneg_left hZ hθ)) (by norm_num)

end Chowla.Entropy
