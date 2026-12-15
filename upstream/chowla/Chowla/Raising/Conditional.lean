module

public import Chowla.Raising.Compare

/-! # Approximation of the conditional row mean

The conditional kernel gives a convex combination separately for each
residue progression. The same approximation is reused whenever the
conditioning label is the same.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

lemma scaled_conditional {Ω : Type*} [Fintype Ω] {W : Waves} {K : ℝ}
    {w : Ω → ℝ} {u : Ω → Word} (hK : 0 ≤ K) (hw : ∀ x, 0 ≤ w x)
    (hu : ∀ x, W.Scaled K (u x)) :
    W.Scaled K (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) := by
  have h : 0 ≤ ∑ x, w x := sum_nonneg fun x _ => hw x
  have h₁ : ∑ x, w x / ∑ y, w y ≤ 1 := by
    rw [← sum_div]
    rcases h.eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact zero_le_one
    exact (div_self hz.ne').le
  have he : (fun n => cav w (fun x => u x n) / ((∑ x, w x : ℝ) : ℂ)) =
      (fun n => cav (fun x => w x / ∑ y, w y) (fun x => u x n)) := by
    funext n
    rw [cav, cav, Finset.sum_div]
    exact sum_congr rfl fun x _ => by rw [Complex.ofReal_div]; ring
  rw [he]
  exact scaled_average hK (fun x => div_nonneg (hw x) h) h₁ hu

namespace Stage.Rounded

variable {S : Stage} {r : ℝ} {W : Waves} {a : Word} {K δ D e : ℝ}
  {f : S.Frame r} (R : Rounded f W a K δ D)
  {J : Type*} [DecidableEq J] (G : S.Sample r → J)

lemma local_rows (hK : 0 ≤ K) (x : S.Sample r) :
    LocalRows W S.P S.N (2*K) (fun i => R.experiment.CRow G i x) := by
  intro i b
  let w := fun y => if G y = G x ∧ (f.residue i y).val = b.val then S.prob r y else 0
  have hw (y) : 0 ≤ w y := ite_nonneg (f.prob_nonneg y) le_rfl
  refine ⟨_, scaled_conditional (by positivity : 0 ≤ 2*K) hw (R.cost i), ?_⟩
  intro n hn
  change conditionalWord (S.prob r) G (f.residue i) (R.words i) x n = _
  have he : conditionalWeights (S.prob r) G (f.residue i) x n = w := by
    funext y
    simp only [conditionalWeights, hn, w]
  rw [conditionalWord, he]

/-- A word for each sample chosen as a function of the label. -/
structure Choice (e : ℝ) where
  u : S.Sample r → Word
  cost : ∀ x, W.Scaled (2*K) (u x)
  determined : ∀ x y, G x = G y → u x = u y
  error : ∀ x, energy ((fun n : Fin S.N => u x n.val) - R.experiment.C G x) ≤ (2*K*e)^2

lemma choose (hK : 0 < K) (happ : Approximation W S.P S.N e) :
    Nonempty (R.Choice G e) := by
  have h₁ (x : S.Sample r) :
      ∃ c : Word, W.Scaled (2*K) c ∧
        energy ((fun n : Fin S.N => c n.val) - R.experiment.C G x) ≤ (2*K*e)^2 :=
    happ (by positivity : 0 < 2*K) _ (R.local_rows G hK.le x)
  choose c hc he using h₁
  let rep := fun x => Set.rangeSplitting G (Set.rangeFactorization G x)
  have hrep (x) : G (rep x) = G x := Set.apply_rangeSplitting G _
  refine ⟨⟨fun x => c (rep x), fun _ => hc _, ?_, ?_⟩⟩
  · intro x y hxy
    exact congrArg c (congrArg (Set.rangeSplitting G)
      ((Set.rangeFactorization_eq_rangeFactorization_iff x y).mpr hxy))
  · intro x
    rw [← R.experiment.C_eq_of_eq (hrep x)]
    exact he _

variable {R G}

namespace Choice

variable (T : R.Choice G e)

/-- The assembled upper test. -/
def result : Word := S.assemble T.u

/-- The local test and its square in block coordinates. -/
def Z (x : S.Sample r) (v : Fin S.N) : ℂ := T.u x v.val

def Zsq (x : S.Sample r) (v : Fin S.N) : ℂ := ((‖T.Z x v‖ ^ 2 : ℝ) : ℂ)

lemma tile_result (x : S.Sample r) : S.tile T.result x = T.Z x := tile_assemble T.u x

lemma tile_squares (x : S.Sample r) : S.tile (squares T.result) x = T.Zsq x := by
  funext n
  change ((‖S.tile T.result x n‖ ^ 2 : ℝ) : ℂ) = _
  rw [T.tile_result]
  rfl

lemma window : InWindow S.Y (r+2*S.ξ) T.result := f.assemble_window T.u

lemma aligned (hW : Relative W) (hK : 0 ≤ K) : W.Aligned S.N (2*K) T.result :=
  assemble_aligned hW (by positivity) T.cost

lemma covered : S.Covered r T.result := assemble_covered T.u

lemma Z_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Z x v‖ ≤ 2*K := (T.cost x).bound (by positivity) v.val

lemma Zsq_bound (hK : 0 ≤ K) (x : S.Sample r) (v : Fin S.N) :
    ‖T.Zsq x v‖ ≤ (2*K)^2 := by
  rw [Zsq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (T.Z_bound hK x v) _

lemma Z_eq {x y : S.Sample r} (hxy : G x = G y) : T.Z x = T.Z y := by
  funext n
  exact congrFun (T.determined x y hxy) n.val

lemma Zsq_eq {x y : S.Sample r} (hxy : G x = G y) : T.Zsq x = T.Zsq y := by
  funext n
  rw [Zsq, Zsq, T.Z_eq hxy]

end Choice
end Stage.Rounded
end Chowla.Raise

