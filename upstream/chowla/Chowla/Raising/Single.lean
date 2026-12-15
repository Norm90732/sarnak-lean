module

public import Chowla.Raising.Finish
public import Chowla.Ladder.Raise

/-! # A single raising step in harmonic measure (Appendix A.5)

`Stage.Valid.raised` has the exact conclusion used by the walk and the
two-band ladder. Its remaining numerical conditions, collected in
`Stage.Budget`, are independent of the word and the support radius.
-/

@[expose] public section
noncomputable section
open Real (exp log)

namespace Chowla.Raise
open Levels Levels.Harmonic Levels.Band

namespace Stage

variable {S : Stage} {W : Waves} {K K' δ δ' D e η L t z : ℝ} {n : ℕ}

/-- Scalar conditions for net size, entropy, and the final error at the
largest cost permitted in the raising step. -/
structure Budget (S : Stage) (z : ℝ) (n : ℕ) (η L t : ℝ) : Prop where
  samples : 0 < n
  mesh : 0 ≤ η
  parameter : 0 < t
  small : t ≤ 1/3
  entropy : 1 ≤ S.messageCap (n * L)
  information : S.infoError (S.messageCap (n * L)) ≤ 1
  price : 5 * S.price (exp (Real.sqrt z)) (netError S.h n (2*exp (Real.sqrt z)) η t)
      (S.messageCap (n * L)) (exp (-z)) ≤ exp (-z/2)

lemma Valid.price_mono (h : S.Valid) (hK : 0 ≤ K) (hKK : K ≤ K')
    (hδ : 0 ≤ δ) (hδδ : δ ≤ δ') (he : 0 ≤ e) :
    S.price K δ D e ≤ S.price K' δ' D e := by
  have := h.drift_pos
  have hk := hK.trans hKK
  unfold price gridError localError
  gcongr

lemma Valid.net_mono (h : S.Valid) (hη : 0 ≤ η) (ht : 0 ≤ t) (hK : 0 ≤ K) (hKK : K ≤ K') :
    0 ≤ netError S.h n (2*K) η t ∧
    netError S.h n (2*K) η t ≤ netError S.h n (2*K') η t := by
  have hh : (1:ℝ) ≤ S.h := by exact_mod_cast h.length
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 4*S.h by linarith)
  unfold netError
  exact ⟨by positivity, mul_le_mul_of_nonneg_right (by linarith) (by positivity)⟩

/-- The finite form of the raising lemma. The mesh and the approximation
input refer only to the fixed wave class. -/
theorem Valid.raised (h : S.Valid) (hW : Relative W) (hb : S.Budget z n η L t)
    (hnet : AtomNet W S.h η L) (happ : Approximation W S.P S.N (exp (-z))) :
    Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z := by
  intro r K a hr hr' hk hk' ha hcost
  have f : S.Frame r := ⟨h, hr, hr'⟩
  have hK : 0 < K := zero_lt_one.trans_le hk
  obtain ⟨hδ,hδδ⟩ := h.net_mono (n := n) hb.mesh hb.parameter.le hK.le hk'
  have ht := hnet.hull h.length hb.samples (by positivity : 0 ≤ 2*K) hb.parameter hb.small
  obtain ⟨c,hw,hc,hcomp⟩ := f.raise_from_dictionary hW hK hδ (Real.exp_pos _).le hb.entropy
    hb.information ht happ ha hcost
  refine ⟨c,hw,hc,hcomp.combined.trans (le_trans ?_ hb.price)⟩
  exact mul_le_mul_of_nonneg_left (h.price_mono hK.le hk' hδ hδδ (Real.exp_pos _).le)
    (by norm_num)

end Stage

/-- The norm consequence of raising follows from positivity of the squared
distance from the lowered upper test. -/
theorem size_lower_bound {S : Stage} {W : Waves} {a : Word} {K r z : ℝ}
    (h : S.Valid) (hraise : Ladder.Raised W S.P S.X S.Y S.h S.N S.ξ z)
    (hr : 1 ≤ r) (hr' : r ≤ 3) (hk : 1 ≤ K) (hk' : K ≤ exp (Real.sqrt z))
    (ha : InWindow S.X r a) (hcost : W.Aligned S.h K a) :
    size (U S.P a) ≤ size a + 2 * exp (-z / 4) := by
  obtain ⟨c,hc,_,he⟩ := hraise hr hr' hk hk' ha hcost
  have hfin := finite_U h.prime hc.finite
  have h₁ := cross_diff_le a hfin (size (U S.P a)^2)
  have h₂ := size_sub ha.finite hfin 1
  rw [one_smul, one_pow, one_mul, mul_one] at h₂
  have h₃ := sq_nonneg (size (a - U S.P c))
  have h₄ := le_max_right (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)
  have h₅ : size (U S.P a)^2 ≤ size a ^ 2 + 2 * exp (-z / 2) := by
    have h₆ := (abs_le.mp h₁).1
    linarith only [he,h₂,h₃,h₄,h₆, abs_nonneg (size c^2 - size (U S.P a)^2),
      le_max_left (0:ℝ) (size (U S.P c)^2 - size (U S.P a)^2)]
  have h₆ : exp (-z/2) = exp (-z/4)^2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [h₆] at h₅
  apply le_of_sq_le_sq _ (add_nonneg (size_nonneg _) (by positivity))
  nlinarith only [h₅, mul_nonneg (size_nonneg a) (Real.exp_pos (-z/4)).le,
    sq_nonneg (exp (-z / 4))]

end Chowla.Raise

