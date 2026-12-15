module

public import Chowla.Raising.Net
public import Chowla.Raising.Jensen

/-! # Rounding the sampled lower rows

Each individual row reads at most two consecutive aligned lower blocks.
Rounding these rows in their local coordinates gives a uniform finite
dictionary. The error will be charged only after averaging the row weights.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma dictionary_entropy {Ω : Type*} [Fintype Ω] {p : Ω → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1)
    {q : ℕ} (hq : 0 < q) (b : Ω → Fin q) {D : Finset Word} (hD : D.Nonempty)
    (v : Ω → Word) (hv : ∀ x, v x ∈ D) :
    entropy p (joint b v) ≤ Real.log q + Real.log D.card := by
  let d := fun x => (⟨v x, hv x⟩ : D)
  have he : entropy p (joint b v) = entropy p (joint b d) :=
    entropy_congr (fun i j => by simp [d])
  rw [he]
  refine (ent_le_card hp).trans_eq ?_
  rw [hp1, one_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, Nat.cast_mul]
  exact Real.log_mul (by exact_mod_cast hq.ne') (by exact_mod_cast (card_pos.mpr hD).ne')

namespace Stage

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D L : ℝ}

/-- Common entropy limit for residue and dictionary word. -/
def messageCap (S : Stage) (L : ℝ) : ℝ := Real.log (2 * (S.B:ℝ)) + L

/-- Error parameter in the finite conditioning lemma, with exact uniform
initial residues. -/
def infoError (S : Stage) (D : ℝ) : ℝ :=
  rowError S.P.card (overlapCap S.N S.B) D 0

/-- A table of approximations of the lower rows on the sampled grid. -/
structure Rounded (f : S.Frame r) (W : Waves) (a : Word) (K δ D : ℝ) where
  words : S.P → S.Sample r → Word
  cost : ∀ i x, W.Scaled (2*K) (words i x)
  close : ∀ i x t, t < S.h → ‖words i x t - f.raw a i x t‖ ≤ δ
  entropy : ∀ i, Entropy.entropy (S.prob r) (joint (f.residue i) (words i)) ≤ D

lemma Frame.rounded (f : S.Frame r) (hW : Relative W)
    (ha : W.Aligned S.h K a) (hnet : HullNet W S.h (2*K) δ L) :
    Nonempty (Rounded f W a K δ (S.messageCap L)) := by
  obtain ⟨T,hT,hlog,hcost,hcover⟩ := hnet
  have hs (i : S.P) (x : S.Sample r) :
      ∃ d ∈ T, ∀ t < S.h, ‖d t - f.raw a i x t‖ ≤ δ := by
    obtain ⟨v,hv,he⟩ := hW.segment (f.offset_pos i x) f.length ha
    obtain ⟨d,hd,hh⟩ := hcover v hv
    refine ⟨d,hd,fun t ht => ?_⟩
    simpa only [Valid.raw, he t ht] using hh t ht
  choose u hu hclose using hs
  refine ⟨⟨u, fun i x => hcost _ (hu i x), hclose, ?_⟩⟩
  intro i
  have hp := (f.prime _ i.property).pos
  refine (dictionary_entropy f.prob_nonneg f.prob_sum hp _ hT _ (hu i)).trans ?_
  exact add_le_add (Real.log_le_log (Nat.cast_pos.mpr hp)
    (by exact_mod_cast f.prime_le i.property)) hlog

namespace Rounded

variable {f : S.Frame r} (R : Rounded f W a K δ D)

/-- The finite row experiment for this table. -/
abbrev experiment : Family (S.Sample r) S.P where
  N := S.N
  P := S.B
  q := fun i => i.val
  p := S.prob r
  w := S.w
  b := f.residue
  a := R.words
  K := 2*K
  D := D
  W := 2
  χ := 0

lemma epsilon : R.experiment.ε = S.infoError D := by
  simp only [Family.ε, infoError, Fintype.card_coe]

lemma word_bound (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (t : ℕ) :
    ‖R.words i x t‖ ≤ 2*K := (R.cost i x).bound (by positivity) t

lemma hypotheses (hK : 0 ≤ K) (hD : 1 ≤ D) (he : S.infoError D ≤ 1) :
    R.experiment.Hyp := by
  refine ⟨f.geo, f.prob_nonneg, f.prob_sum, S.w_nonneg, f.weight_sum, f.weight_max,
    hD, le_rfl, by norm_num [experiment], ?_, R.epsilon.trans_le he,
    R.word_bound hK, R.entropy, ?_⟩
  · change 0 ≤ 2*K
    positivity
  · change ∀ b : ∀ i : S.P, Fin i.val, atom (S.prob r) (fun x i => f.residue i x) b ≤
      (1+0) / Fintype.card (∀ i : S.P, Fin i.val)
    intro b
    rw [f.residue_atom, add_zero]

lemma row_distance (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v - lifted i.val a (S.point x v)‖ ≤ spike (f.residue i x) v * δ := by
  rw [← f.response_raw]
  change ‖response (f.residue i) (R.words i) x v - response (f.residue i) (f.raw a i) x v‖ ≤ _
  rw [response, response, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (R.close i x _ (f.index_lt i v)) (spike_nonneg ..)

lemma mark_eq (x : S.Sample r) (v : Fin S.N) :
    R.experiment.ν x v = (Band.mark S.P (S.point x v) : ℂ) := by
  change cav S.w (fun i => (spike (f.residue i x) v : ℂ)) = _
  rw [cav_ofReal, f.mark_eq]
  congr 1
  exact avg_congr fun i => by simp only [spike, f.residue_iff]

end Rounded
end Stage
end Chowla.Raise

