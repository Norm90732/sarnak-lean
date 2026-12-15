module

public import Chowla.Raising.Pointwise

/-! # Error of the local row rounding after averaging the divisibility weights -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Entropy Entropy.Row

variable (S : Stage) {r : ℝ}

/-- Restrict a sequence to a sampled block, in local zero-based coordinates. -/
def tile (a : Word) (x : S.Sample r) : Fin S.N → ℂ := fun v => a (S.point x v)

/-- Raw off-diagonal average with the reciprocal weights frozen. -/
def localOff (r : ℝ) (a : Word) : ℂ :=
  cav S.w fun j => cav S.w fun i => cav (S.prob r) fun x =>
    if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x)

variable {S} {W : Waves} {a : Word} {K δ D : ℝ} {f : S.Frame r}

lemma tile_assemble (u : S.Sample r → Word) (x : S.Sample r) :
    S.tile (S.assemble u) x = (fun n => u x n.val) := funext (S.assemble_point u x)

lemma Valid.tile_transport (h : S.Valid) (a : Word) (x : S.Sample r) :
    S.tile (transport S.P a) x = fun v => cav S.w (fun i => S.tile (lifted i.val a) x v) :=
  funext (fun _ => h.transport_eq _ _)

namespace Rounded

variable (R : Rounded f W a K δ D)

lemma test_round {T : ℝ} (hδ : 0 ≤ δ) (hT : 0 ≤ T) (x : S.Sample r)
    {Z : Fin S.N → ℂ} (hZ : ∀ v, ‖Z v‖ ≤ T) :
    ‖pair (R.experiment.B x - S.tile (transport S.P a) x) Z‖ ≤ 3 * (δ*T) := by
  rw [pair_sub, f.tile_transport]
  change ‖pair (fun v => cav S.w (fun i => R.experiment.row i x v)) Z - _‖ ≤ _
  rw [pair_cav_left, pair_cav_left, ← cav_sub]
  refine norm_cav_le S.w_nonneg f.weight_sum fun i => ?_
  rw [← pair_sub]
  exact row_test_change f.Npos (f.geo.small i) hδ hT (R.row_distance i x) hZ

lemma row_norm (hK : 0 ≤ K) (i : S.P) (x : S.Sample r) (v : Fin S.N) :
    ‖R.experiment.row i x v‖ ≤ spike (f.residue i x) v * (2*K) :=
  norm_response_le (b := f.residue i) (R.word_bound hK i) x v

lemma pair_round_point (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K)
    (i j : S.P) (x : S.Sample r) :
    ‖(if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)) -
      (if i = j then 0 else pair (S.tile (lifted i.val a) x) (S.tile (lifted j.val a) x))‖ ≤
        3*K*δ * rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x) := by
  by_cases hij : i = j
  · simp [hij, rowOverlap]
  simp only [rowOverlap, ite_eq_right hij]
  refine row_pair_change hδ hK (R.row_distance i x) (R.row_distance j x) ?_ (R.row_norm hK j x)
  intro v
  rw [tile, ← f.response_raw]
  exact norm_response_le (b := f.residue i) (a := f.raw a i)
    (fun y t => by rw [Valid.raw, norm_neg]; exact ha _) x v

lemma overlap_average (hF : R.experiment.Hyp) :
    avg S.w (fun j => avg S.w (fun i => avg (S.prob r) (fun x =>
      rowOverlap S.N (fun p : S.P => p.val) i j (f.residue i x) (f.residue j x)))) ≤ 6 := by
  refine le_trans (le_trans (le_of_eq ?_) hF.model_hyp.first) ?_
  · refine avg_congr fun j => ?_
    rw [avg_swap]
    exact avg_congr fun x => avg_congr fun i => rowOverlap_symm S.N _ i j _ _
  · change Real.sqrt (2 * (9 + 2 * 3)) ≤ 6
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num

/-- The overlap average is bounded even when individual overlaps are large. -/
lemma pair_round (hF : R.experiment.Hyp) (hδ : 0 ≤ δ) (hK : 0 ≤ K) (ha : ∀ n, ‖a n‖ ≤ K) :
    ‖R.experiment.off - S.localOff r a‖ ≤ 18*K*δ := by
  have hb := mul_le_mul_of_nonneg_left (R.overlap_average hF)
    (by positivity : 0 ≤ 3*K*δ)
  refine le_trans ?_ (hb.trans_eq (by ring))
  change ‖cav S.w (fun j => cav S.w (fun i => cav (S.prob r) (fun x =>
    if i = j then 0 else pair (R.experiment.row i x) (R.experiment.row j x)))) - _‖ ≤ _
  rw [localOff, ← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun j => ?_)
  rw [← cav_sub, ← mul_avg]
  refine (norm_cav_le_avg S.w_nonneg _).trans (avg_mono S.w_nonneg fun i => ?_)
  rw [← cav_sub, ← mul_avg]
  exact (norm_cav_le_avg f.prob_nonneg _).trans (avg_mono f.prob_nonneg
    (R.pair_round_point hδ hK ha i j))

end Rounded
end Chowla.Raise.Stage

