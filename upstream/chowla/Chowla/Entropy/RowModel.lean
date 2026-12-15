module

public import Chowla.Entropy.RowMoment

/-! # Conditioning a finite family of rows

A model records the messages, residue readouts and the overlap kernel. The
overlap kernel has zero diagonal and is symmetric. Its mean in one uniform
residue is at most three. These are the only geometric hypotheses.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

/-- Data of a row experiment. The message alphabets can differ between rows. -/
structure Model (Ω I : Type*) (M B : I → Type*) where
  p : Ω → ℝ
  w : I → ℝ
  Y : ∀ i, Ω → M i
  b : ∀ i, M i → B i
  d : ∀ i, B i → M i
  L : ∀ i j, B i → B j → ℝ
  m : ℝ
  A : ℝ
  D : ℝ
  χ : ℝ
  C : ℝ

variable {Ω I R : Type*} {M B : I → Type*}

namespace Model

variable (F : Model Ω I M B)

/-- Residue coordinate observed at row `i`. -/
def X (i : I) : Ω → B i := F.b i ∘ F.Y i

/-- The error parameter and the second moment bound used below. -/
def ε : ℝ := rowError F.m F.A F.D F.χ

def H : ℝ := 2 * (9 + F.C * 3)

/-- Overlap as a function of a pair of messages. -/
def K (i j : I) (z : M i × M j) : ℝ := F.L i j (F.b i z.1) (F.b j z.2)

variable [Fintype I]

/-- Total incident overlap evaluated at the original sample. -/
def incident (i : I) (x : Ω) : ℝ := degree F.w F.L i (fun j => F.X j x)

variable [Fintype Ω] [DecidableEq R] [∀ i, DecidableEq (M i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (M i)] [∀ i, Fintype (B i)]

/-- The entropy minimizer is fixed before any test is chosen. -/
abbrev Min (G : Ω → R) : Prop := IsMinLabel F.p F.Y F.w (rowPenalty F.m F.A) G

/-- The actual conditional law of a row message. -/
def law (G : Ω → R) (i : I) (x : Ω) : M i → ℝ := prob F.p G (F.Y i) x

/-- The actual conditional law of a residue. -/
def residue (G : Ω → R) (i : I) (x : Ω) : B i → ℝ := prob F.p G (F.X i) x

/-- Resample a uniform residue, then the actual conditional word. -/
def aux (G : Ω → R) (i : I) (x : Ω) : M i → ℝ :=
  replaceLaw (F.law G i x) (F.b i) (F.d i) (uniformLaw (B i))

/-- The conditional joint law for two rows. -/
def actual (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  prob F.p G (joint (F.Y i) (F.Y j)) x

/-- The product of two independently resampled row laws. -/
def independent (G : Ω → R) (i j : I) (x : Ω) : M i × M j → ℝ :=
  productLaw (F.aux G i x) (F.aux G j x)

/-- Unhalved ℓ¹ cost of the residue replacement. -/
def resCost (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  ∑ t, |F.residue G i x t - uniformLaw (B i) t|

/-- Fractional loss at the sampled residue. -/
def removed (G : Ω → R) (i : I) (x : Ω) : ℝ :=
  loss (F.residue G i x (F.X i x)) (uniformLaw (B i) (F.X i x))

/-- The discrepancy up to the intermediate product of conditional marginals. -/
def delta (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => pairDiff F.p G (F.Y i) (F.Y j) (fun _ => F.K i j)

/-- Weighted discrepancy between the original pair law and the auxiliary law. -/
def pairCost (G : Ω → R) : ℝ :=
  avg F.w fun j => avg F.w fun i => avg F.p fun x =>
    weightedDiff (F.K i j) (F.actual G i j x) (F.independent G i j x)

variable [DecidableEq I]

/-- Assumptions on probabilities, entropy, and overlap in Appendix A.4. -/
structure Hyp : Prop where
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwC : ∀ i, F.w i ≤ F.C / F.m
  hm : 1 ≤ F.m
  hA : 1 ≤ F.A
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hC : 0 ≤ F.C
  he : F.ε ≤ 1
  hY : ∀ i, entropy F.p (F.Y i) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.X i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, B i)
  hd : ∀ i t, F.b i (F.d i t) = t
  hdiag : ∀ i a b, F.L i i a b = 0
  hsymm : ∀ i j a b, F.L i j a b = F.L j i b a
  hL : ∀ i j a b, 0 ≤ F.L i j a b
  hLA : ∀ i j a b, F.L i j a b ≤ F.A
  hmean : ∀ i j a, avg (uniformLaw (B j)) (F.L i j a) ≤ 3

variable {F} {G : Ω → R}

omit [∀ i, Fintype (M i)]

namespace Hyp

lemma nonempty (h : F.Hyp) (i : I) : Nonempty (B i) := by
  by_contra! h₀
  have : IsEmpty Ω := ⟨fun x => h₀.false (F.X i x)⟩
  have h₁ := h.hp1
  simp [sum_of_isEmpty] at h₁

lemma ε_nonneg (h : F.Hyp) : 0 ≤ F.ε :=
  add_nonneg (mul_nonneg (zero_le_one.trans h.hD) (Real.sqrt_nonneg _)) h.hχ

lemma H_nonneg (h : F.Hyp) : 0 ≤ F.H := by
  have := h.hC
  unfold H
  positivity

lemma incident_nonneg (h : F.Hyp) (i : I) (x : Ω) : 0 ≤ F.incident i x :=
  avg_nonneg h.hw fun j => h.hL i j _ _

lemma second (h : F.Hyp) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x ^ 2)) ≤ F.H := by
  let : ∀ i, Nonempty (B i) := h.nonempty
  exact (degree_second h.hw h.hw1 h.hwC h.hdiag h.hL (zero_le_one.trans h.hA)
    h.hLA (by norm_num : (0 : ℝ) ≤ 3) h.hmean (by linarith [h.hχ]) h.hc).trans
      (second_constant h.hm h.hA h.hD h.hχ h.hC h.he)

lemma first (h : F.Hyp) :
    avg F.w (fun i => avg F.p (F.incident i)) ≤ Real.sqrt F.H :=
  Real.le_sqrt_of_sq_le ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 F.incident).trans h.second)

lemma resCost_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.resCost G i x ^ 2)) ≤ 2 * (F.C * F.ε) :=
  hG.row_uniform_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc

lemma resCost_mean (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (F.resCost G i)) ≤ Real.sqrt (2 * (F.C * F.ε)) :=
  Real.le_sqrt_of_sq_le
    ((avg_avg_sq_le h.hw h.hw1 h.hp h.hp1 (F.resCost G)).trans (h.resCost_sq hG))

lemma removed_sq (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.removed G i x ^ 2)) ≤ 2 * (F.C * F.ε) := by
  have hb := hG.row_deficit_bound h.hp h.hp1 h.hw h.hw1 h.hwC h.hm h.hA h.hχ h.hC h.hY h.hc
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2))
  change _ ≤ 2 * avg F.w (fun i => deficit F.p G (F.X i))
  rw [← mul_avg]
  refine avg_mono h.hw fun i => ?_
  let := h.nonempty i
  let f := fun x t => loss (F.residue G i x t) (uniformLaw (B i) t) ^ 2
  have hf : ∀ x y, G x = G y → f x = f y := by
    intro x y hxy
    unfold f residue
    rw [prob_eq_of_eq (p := F.p) (A := F.X i) hxy]
  change avg F.p (fun x => f x (F.X i x)) ≤ _
  rw [← avg_prob h.hp hf, deficit_eq_sum_kl h.hp, mul_sum]
  unfold avg
  refine sum_le_sum fun x _ => ?_
  rcases (h.hp x).eq_or_lt with hx | hx
  · simp [← hx]
  rw [mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (loss_sq_le_kl (prob_nonneg h.hp x) uniformLaw_nonneg
    (sum_prob_eq_one h.hp hx) (sum_uniformLaw _) (fun i _ => uniformLaw_pos i)) hx.le

lemma incident_removed (h : F.Hyp) (hG : F.Min G) :
    avg F.w (fun i => avg F.p (fun x => F.incident i x * F.removed G i x)) ≤
      Real.sqrt (F.H * (2 * (F.C * F.ε))) := by
  apply Real.le_sqrt_of_sq_le
  refine (avg_avg_mul_le h.hw h.hp F.incident (F.removed G)).trans ?_
  exact mul_le_mul h.second (h.removed_sq hG)
    (avg_nonneg h.hw fun _ => avg_nonneg h.hp fun _ => sq_nonneg _) h.H_nonneg

end Hyp
end Model
end Chowla.Entropy.Row

