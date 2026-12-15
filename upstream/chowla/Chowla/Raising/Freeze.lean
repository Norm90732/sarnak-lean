module

public import Chowla.Raising.Grid

/-! # Restoring harmonic weights from a uniform block average -/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Raise
open Levels Levels.Harmonic Entropy Entropy.Row

/-- Harmonic integral with the conventional zero term at the origin. -/
def harmonic (a : Word) : ℂ := ∑' n : ℕ, a n / (n:ℂ)

namespace Stage

variable (S : Stage) {r : ℝ}

/-- Correction from the reciprocal weight at the cell boundary to the true weight. -/
def ratio (x : S.Sample r) (v : Fin S.N) : ℝ :=
  (x.1.val:ℝ) * S.span / S.point x v

/-- Product expectation over the cells, blocks and sites, with the total
reciprocal mass put back. -/
def integral (g : S.Sample r → Fin S.N → ℂ) : ℂ :=
  (S.total r : ℂ) * cav (S.prob r) (fun x => cav (uniformLaw _) (g x))

/-- Expectation over blocks only. -/
def blockIntegral (g : S.Sample r → ℂ) : ℂ := (S.total r : ℂ) * cav (S.prob r) g

variable {S}

namespace Frame

lemma ratio_error (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    |S.ratio x v - 1| ≤ S.drift := by
  have h₁ : (x.1.val:ℝ) * S.span < S.point x v := by
    exact_mod_cast (S.cell_interval_point x v).1
  have h₂ : (S.point x v:ℝ) ≤ (x.1.val:ℝ) * S.span + S.span := by
    exact_mod_cast (S.cell_interval_point x v).2
  have hp : 0 < (S.point x v:ℝ) := lt_of_le_of_lt (by positivity) h₁
  rw [ratio, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr h₁.le))]
  rw [sub_le_comm, le_div_iff₀ hp]
  have hl := (f.span_relative x.1.property).trans (mul_le_mul_of_nonneg_left h₁.le f.drift_pos.le)
  linarith

lemma coefficient (f : S.Frame r) (x : S.Sample r) (v : Fin S.N) :
    S.total r * S.prob r x * uniformLaw (Fin S.N) v * S.ratio x v =
      1 / (S.point x v:ℝ) := by
  have hi : (0:ℝ) < x.1.val := Nat.cast_pos.mpr (f.cell_pos x.1.property)
  have ht := f.total_pos
  have hQ : (0:ℝ) < S.Q := Nat.cast_pos.mpr f.Qpos
  have hN : (0:ℝ) < S.N := Nat.cast_pos.mpr f.Npos
  have hp : (0:ℝ) < S.point x v :=
    Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt (S.point_bounds x v).1)
  simp only [prob, uniformLaw, ratio, Fintype.card_fin, span, Nat.cast_mul]
  field_simp

lemma harmonic_eq (f : S.Frame r) {a : Word} (ha : S.Covered r a) :
    harmonic a = S.integral (fun x : S.Sample r => fun v =>
      (S.ratio x v:ℂ) * a (S.point x v)) := by
  let g := fun n : ℕ => a n / (n:ℂ)
  have hs : support g ⊆ Set.range (fun z : S.Sample r × Fin S.N => S.coord z) := by
    intro n hn
    exact ha n fun h => hn (by simp [g, h])
  change (∑' n, g n) = _
  rw [← (S.coord_injective r).tsum_eq hs, tsum_fintype, Fintype.sum_prod_type]
  simp only [integral, cav, mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun v _ => ?_
  have he := congrArg Complex.ofReal (f.coefficient x v)
  push_cast at he
  change a (S.point x v) / (S.point x v:ℂ) = _
  rw [div_eq_mul_inv, mul_comm, ← one_div, ← he]
  ring

lemma blockIntegral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → ℂ}
    (hg : ‖cav (S.prob r) g‖ ≤ T) : ‖S.blockIntegral g‖ ≤ S.total r * T := by
  rw [blockIntegral, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos f.total_pos]
  exact mul_le_mul_of_nonneg_left hg f.total_pos.le

lemma integral_norm {T : ℝ} (f : S.Frame r) {g : S.Sample r → Fin S.N → ℂ}
    (hg : ∀ x v, ‖g x v‖ ≤ T) : ‖S.integral g‖ ≤ S.total r * T := by
  let : Nonempty (Fin S.N) := ⟨⟨0, f.Npos⟩⟩
  refine f.blockIntegral_norm (norm_cav_le f.prob_nonneg f.prob_sum fun x => ?_)
  exact norm_cav_le uniformLaw_nonneg (sum_uniformLaw _) (hg x)

/-- Uniform bounded-integrand error when the reciprocal weight is frozen. -/
lemma freeze {T : ℝ} (f : S.Frame r) {a : Word} (ha : S.Covered r a)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ ≤ T) :
    ‖harmonic a - S.integral (fun x : S.Sample r => fun v => a (S.point x v))‖ ≤
      S.total r * (S.drift * T) := by
  rw [f.harmonic_eq ha]
  simp only [integral, ← mul_sub, ← cav_sub]
  refine f.integral_norm (g := fun x : S.Sample r => fun v =>
    (S.ratio x v:ℂ) * a (S.point x v) - a (S.point x v)) ?_
  intro x v
  rw [← sub_one_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (f.ratio_error x v) (hT x v) (norm_nonneg _) f.drift_pos.le

/-- Pairing version, allowing the first argument to be an unbounded
divisibility multiplier. -/
lemma freeze_ip {T : ℝ} (f : S.Frame r) {a b : Word}
    (hab : ∀ n, a n ≠ 0 → b n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n)
    (hT : ∀ (x : S.Sample r) v, ‖a (S.point x v)‖ * ‖b (S.point x v)‖ ≤ T) :
    ‖ip a b - S.blockIntegral (fun x : S.Sample r =>
      pair (fun v => a (S.point x v)) (fun v => b (S.point x v)))‖ ≤
      S.total r * (S.drift * T) := by
  have hc : S.Covered r (fun n => a n * conj (b n)) := by
    intro n hn
    exact hab n (fun ha => hn (by simp [ha])) (fun hb => hn (by simp [hb]))
  exact f.freeze hc (fun x v => by simpa only [norm_mul, Complex.norm_conj] using hT x v)

end Frame
end Stage
end Chowla.Raise

