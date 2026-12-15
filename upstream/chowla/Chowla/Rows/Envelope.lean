module

public import Chowla.Rows.Separate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Field

/-! # Simultaneous discrepancy for a finite family of row tests -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Deterministic majorant for all adaptive choices of a finite index. -/
theorem exp_envelope (F : ι → ℕ → ℝ)
    (hf : ∀ a, Depends M (F a))
    (hm : ∀ a, Haar.mean M (fun n => exp (F a n)) ≤ exp 18) :
    ∃ G, Depends M G ∧ Haar.mean M G ≤ log (Fintype.card ι) + 18 ∧
      ∀ a n, F a n ≤ G n := by
  let C := log (Fintype.card ι) + 18
  let S (n) := ∑ a, exp (F a n)
  have hs : Depends M S :=
    fun x y h => sum_congr rfl fun a _ => congrArg exp (hf a x y h)
  refine ⟨fun n => S n / exp C + (C - 1), hs.map (fun x => x / exp C + (C-1)), ?_, ?_⟩
  · have hc : Haar.mean M S ≤ exp C := by
      unfold S C
      rw [mean_sum M _ (fun a n => exp (F a n)), exp_add, exp_log (by positivity)]
      exact (sum_le_sum (fun a (_ : a ∈ univ) => hm a)).trans_eq
        (by rw [sum_const, card_univ, nsmul_eq_mul])
    simp only [div_eq_mul_inv]
    rw [mean_add, mean_mul_const, mean_const, ← div_eq_mul_inv]
    have he := (div_le_one (exp_pos C)).mpr hc
    change _ ≤ C
    linarith only [he]
  intro a n
  have hs' : exp (F a n) ≤ S n := single_le_sum
    (f := fun b => exp (F b n)) (fun _ _ => (exp_pos _).le) (mem_univ _)
  have he := add_one_le_exp (F a n - C)
  rw [exp_sub] at he
  linarith only [he, div_le_div_of_nonneg_right hs' (exp_pos C).le]

omit [Nonempty ι] [Fintype ι] in
theorem mean_slide (N : ℕ) (hn : 0 < N) {f : ℕ → ℝ} (hf : Depends M f) :
    Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) = Haar.mean M f := by
  have : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  rw [show Haar.mean M (fun n => 𝔼 i : Fin N, f (n+i.val)) =
      𝔼 i : Fin N, Haar.mean M (fun n => f (n+i.val)) from
      expect_comm univ univ (fun z : ZMod M => fun i : Fin N => f (z.val+i.val))]
  simp only [mean_shift M hf, Fintype.expect_const]

private theorem payoff_compare {w : ℝ} (ht : 0 < t) (hw : 0 ≤ w)
    {f : ℝ} (hf : |f| ≤ 4) (z : ℝ) :
    w * (z-1) * f ≤ (1/t)*payoff δ t w f (min z D) +
      16 * δ * w + 4 * (w * (z - min z D)) := by
  have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hf)
    (mul_nonneg hw (sub_nonneg.mpr (min_le_left z D)))
  unfold payoff
  rw [← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ ht.ne', one_mul]
  linarith only [hh]

def rowSum (e : ℕ) (W : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) : ℝ :=
  𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) * f i

private theorem pointwise (g : Geometry M N H e m W B) (hr : Rate B R δ D t)
    (Z : ℕ → ℝ) (n : ℕ) (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    rowSum e W n (fun i => (Z (n+i.val)-1)*f i) ≤
      ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n +
      16*δ * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val)) +
      4 * (𝔼 i : Fin N, Erase.mark e (n+i.val) * W (n+i.val) *
        (Z (n+i.val) - clip D Z (n+i.val))) := by
  let F (i : Fin N) := payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))
  have he : (𝔼 i : Fin N, Erase.mark e (n+i.val) * F i) =
      ((e:ℝ)/N) * score e W Z δ D t f n := expect_mark e n F
  rw [show ((e:ℝ)/N * (1/t)) * score e W Z δ D t f n =
      (1/t) * (((e:ℝ)/N) * score e W Z δ D t f n) by ring, ← he,
      mul_expect, mul_expect, mul_expect, ← expect_add_distrib, ← expect_add_distrib]
  unfold rowSum
  refine expect_le_expect fun i _ => ?_
  have hh := mul_le_mul_of_nonneg_left
    (payoff_compare (D := D) (δ := δ) hr.pos (g.nonneg (n+i.val)) (hf i) (Z (n+i.val)))
    (Erase.mark_nonneg e (n+i.val))
  dsimp only
  unfold F clip
  linarith only [hh]

theorem Geometry.envelope (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (hc : log (Fintype.card ι) + 18 ≤ t*H*δ)
    (f : ι → Fin N → ℝ) (hf : ∀ a i, |f a i| ≤ 4) :
    ∃ G : ℕ → ℝ, Depends M G ∧ Haar.mean M G ≤ 23*δ ∧
      ∀ a n, rowSum e W n (fun i => (Z (n+i.val)-1)*f a i) ≤ G n := by
  obtain ⟨A, ha, hma, hle⟩ := exp_envelope (fun a => score e W Z δ D t (f a))
    (fun a => g.score_period hz D t (f a)) (fun a => g.score_moment hz hr (f a) (hf a))
  let U (n : ℕ) := Erase.mark e n * W n
  let V (n : ℕ) := U n * (Z n - clip D Z n)
  let slide (F : ℕ → ℝ) (n : ℕ) := 𝔼 i : Fin N, F (n+i.val)
  have hs {F} (h : Depends M F) : Depends M (slide F) :=
    fun x y he => expect_congr rfl fun i _ => h _ _ (he.add_right i.val)
  have hu : Depends M U := g.marked.of_dvd g.period
  have hv : Depends M V := hu.mul (hz.depends.map fun z => z - min z D)
  let c := (e:ℝ)/N * (1/t)
  have ht := hr.pos
  have hδ := hr.small
  have cp : 0 ≤ c := by unfold c; positivity
  refine ⟨fun n => c * A n + 16*δ * slide U n + 4 * slide V n, ?_, ?_, ?_⟩
  · intro x y he
    dsimp only
    rw [ha _ _ he, hs hu _ _ he, hs hv _ _ he]
  · have hc' : c * Haar.mean M A ≤ 3*δ := by
      refine (mul_le_mul_of_nonneg_left (hma.trans hc) cp).trans ?_
      have hn := g.positive
      have hl : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast g.long
      unfold c
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hl hδ.le]
    unfold slide
    rw [mean_add, mean_add, mean_const_mul, mean_const_mul, mean_const_mul,
      mean_slide N g.positive hu, mean_slide N g.positive hv]
    have hu' : Haar.mean M U ≤ 1 := g.mass
    have hv' : Haar.mean M V ≤ δ := g.tail hz hr
    linarith only [hc', mul_le_mul_of_nonneg_left hu' hδ.le, hv']
  intro a n
  exact (pointwise g hr Z n (f a) (hf a)).trans <| add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left (hle a n) cp) le_rfl) le_rfl

end Chowla.Rows
