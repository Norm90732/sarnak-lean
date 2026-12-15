module

public import Chowla.Entropy.Incidence
public import Chowla.Entropy.Stage
import Mathlib.Tactic.Positivity

/-! # Entropy bound for a fixed tuple of bins

The input assumptions are numerical caps, mass and window bounds, and
the finite alphabets of the preceding stage. Both the posterior estimate
and the bound on intersections are proved for the actual incidences.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Entropy.Ordinary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → Type*} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)]
  {B Ω : Type*} [Fintype B] [DecidableEq B] [Fintype Ω] [DecidableEq Ω]
  {M : B → (∀ i, T i) → Type*} [∀ b d, Fintype (M b d)] [∀ b d, DecidableEq (M b d)]
  {N H : ℕ} (u : Cut) (k : ℕ)

/-- One application of the entropy lemma at fixed bins. Here W belongs
to the cutoff law, while a denotes the old residue weight. -/
theorem prime_stage
    (W : Obs) (s : ℕ → ℕ → B × Ω) (r : ∀ i, T i → ℕ) (z : B → ℕ) (a : B → Fin N → ℝ)
    (A : ∀ b d, Ω → M b d) (f : ∀ b, Fin N → ∀ d, M b d → ℝ)
    (B₀ L ρ θ : ℝ) (R : ι → ℝ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (hN : 0 < N) (hsize : ∀ d, N ≤ step r d * H)
    (hwin : ∀ d, (step r d : ℝ) * H / N ≤ L)
    (hW : Bdd W) (hW₀ : ∀ X n, 0 ≤ W X n) (hWnorm : I u k W ≤ 1)
    (hB : 0 < B₀) (ha : ∀ b v, 0 ≤ a b v) (hA : ∀ b v, a b v ≤ B₀)
    (hR : ∀ i t y, extra (r i) y t ≤ R i)
    (hmass : I u k (fun X n => W X n * ∑ v : Fin N,
      (a (s X n).1 v * ∏ i, binWeight (r i) (z (s X n).1 + v)) / N) ≤ 1)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ)
    (hcard : ∀ b d, (Fintype.card (M b d) : ℝ) ≤ Real.exp (H * ρ / B₀))
    (hf : ∀ b v d x, |f b v d x| ≤ 1) :
    StageOutput u k W s (incidence r z a) A f (H * ρ / B₀) θ
      ((2 : ℝ)^Fintype.card ι)⁻¹
      (L * ((2 : ℝ)^Fintype.card ι)⁻¹ * ρ * (∏ i, R i) / θ) := by
  let η (_ : ∀ i, T i) := (Fintype.card (∀ i, T i) : ℝ)⁻¹
  have hη (d) : 0 ≤ η d := by unfold η; positivity
  have hnorm : ∑ d, η d = 1 := by
    simp only [η, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  have hr : 0 ≤ ∏ i, R i := by
    refine prod_nonneg fun i _ => ?_
    obtain ⟨t⟩ := ‹∀ i, Nonempty (T i)› i
    exact (extra_nonneg (hp i) 0 t).trans (hR i t 0)
  refine sparse_contraction u k W s (incidence r z a)
    (fun d => η d * step r d / N * B₀ * ∏ i, R i) A f _ _ _ _ hW hW₀ hWnorm
    (incidence_nonneg r z a hp ha) ?_ (by positivity) (incidence_post r z a hp hsep ha)
    (fun d => mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (hη d)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB.le) hr)
    (incidence_cap r z a hp ha hA hR) (incidence_sparse r z a hp hsep hH hinj hsize)
    (by positivity) hθ hcard hf ?_
  · simpa only [incidence_mass r z a hp hsep] using hmass
  · exact charge_bound_of_window η (fun d => step r d) hη hnorm
      (by exact_mod_cast hN) hB hr (by positivity) hρ hθ hwin

end Chowla.Entropy.Ordinary
