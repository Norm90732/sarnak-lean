module

public import Chowla.Raising.Local

/-! # Restoring the harmonic mass in the four block calculations -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic Levels.Band Entropy Entropy.Row

variable {S : Stage} {W : Waves} {a : Word} {r K δ D e : ℝ} {f : S.Frame r}

/-- Uniform bound for the reciprocal-weight error per unit of sampled mass. -/
def gridError (S : Stage) (K : ℝ) : ℝ := S.drift * (16 * (S.B:ℝ)^2 * K^2)

lemma Valid.grid_nonneg (h : S.Valid) (K : ℝ) : 0 ≤ S.gridError K :=
  mul_nonneg h.drift_pos.le (by positivity)

lemma Frame.restore_off (f : S.Frame r) (ha : InWindow S.X r a) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖S.off a - (S.total r:ℂ) * S.localOff r a‖ ≤ S.total r * S.gridError K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans (hb 0)
  rw [off, localOff, ← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun j => ?_
  rw [← mul_cav]
  refine cav_distance S.w_nonneg f.weight_sum fun i => ?_
  by_cases hij : i = j
  · simp only [hij, ite_true, cav_const f.prob_sum, mul_zero, sub_zero, norm_zero]
    exact mul_nonneg f.total_pos.le (f.grid_nonneg _)
  simp only [ite_eq_right hij]
  refine f.freeze_ip (a := lifted i.val a) (b := lifted j.val a)
    (T := 16 * (S.B:ℝ)^2 * K^2) ?_ ?_
  · exact fun n hn _ => f.covers_window (f.lifted_cover ha i) n hn
  intro x v
  refine (mul_le_mul (f.lifted_bound hb i _) (f.lifted_bound hb j _)
    (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_nonneg (sq_nonneg (S.B:ℝ)) (sq_nonneg K)]

namespace Rounded.Choice

variable {R : Rounded f W a K δ D} {J : Type*} [DecidableEq J] {G : S.Sample r → J}
  (T : R.Choice G e)

lemma restore_power (hK : 0 ≤ K) :
    ‖((size T.result ^ 2 : ℝ) : ℂ) - (S.total r:ℂ) * T.power‖ ≤
      S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have hb (x : S.Sample r) (v : Fin S.N) :
      ‖T.result (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change ‖S.tile T.result x v‖ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result, ← sq]
    refine (pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) 2).trans ?_
    have ht := le_mul_of_one_le_left (sq_nonneg K) (one_le_pow₀ hB (n := 2))
    linarith only [ht, sq_nonneg K]
  have hp := f.freeze_ip (a := T.result) (b := T.result) (fun n hn _ => T.covered n hn) hb
  change ‖ip T.result T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile T.result x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_self, blockIntegral, T.tile_result, pair_self, power, gridError] using hp

lemma restore_adj (hK : 0 ≤ K) (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip a (U S.P T.result) - (S.total r:ℂ) * T.adj‖ ≤ S.total r * S.gridError K := by
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖transport S.P a (S.point x v)‖ * ‖T.result (S.point x v)‖ ≤
        16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile T.result x v‖ ≤ _
    rw [T.tile_result]
    refine (mul_le_mul (f.transport_bound hb _) (T.Z_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := transport S.P a) (b := T.result)
    (fun n _ hn => T.covered n hn) ht
  change ‖ip (transport S.P a) T.result - S.blockIntegral (fun x : S.Sample r =>
    pair (S.tile (transport S.P a) x) (S.tile T.result x))‖ ≤ _ at hp
  simpa only [ip_transport f.prime T.window.finite, blockIntegral, T.tile_result, adj,
    gridError] using hp

lemma restore_mark (hK : 0 ≤ K) :
    ‖ip (fun n => (mark S.P n:ℂ) - 1) (squares T.result) - (S.total r:ℂ) * T.marked‖ ≤
      S.total r * S.gridError K := by
  let m : Word := fun n => (mark S.P n:ℂ) - 1
  have hm (x : S.Sample r) : S.tile m x = R.experiment.ν x - 1 := by
    funext v
    rw [Pi.sub_apply, R.mark_eq]
    rfl
  have hB : (1:ℝ) ≤ S.B := by exact_mod_cast f.base
  have ht (x : S.Sample r) (v : Fin S.N) :
      ‖m (S.point x v)‖ * ‖squares T.result (S.point x v)‖ ≤ 16 * (S.B:ℝ)^2 * K^2 := by
    change _ * ‖S.tile (squares T.result) x v‖ ≤ _
    rw [T.tile_squares]
    refine (mul_le_mul (f.mark_bound _) (T.Zsq_bound hK x v)
      (norm_nonneg _) (by positivity)).trans ?_
    have h₁ := le_mul_of_one_le_right (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) hB
    linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg K),
      mul_nonneg (Nat.cast_nonneg S.B : (0:ℝ) ≤ S.B) (sq_nonneg K)]
  have hp := f.freeze_ip (a := m) (b := squares T.result)
    (fun n _ hn => T.covered n (fun hz => hn (by simp [squares,hz]))) ht
  change ‖ip m (squares T.result) - S.blockIntegral (fun x : S.Sample r =>
      pair (S.tile m x) (S.tile (squares T.result) x))‖ ≤ _ at hp
  simp only [blockIntegral, hm, T.tile_squares] at hp
  exact hp

end Rounded.Choice
end Chowla.Raise.Stage

