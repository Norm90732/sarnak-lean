module

public import Chowla.Entropy.RowMean

/-! # Second moment of the total overlap incident to a fixed row

Under the independent uniform law, one coordinate can be resampled without
changing the expectation. This proves the pair and triple estimates for
different residue moduli by a finite permutation.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Means

variable {I J : Type*} [Fintype I] [Fintype J]

lemma avg_square_expand (w : I → ℝ) (p : J → ℝ) (F : I → J → ℝ) :
    avg w (fun i => (avg p (F i)) ^ 2) =
      avg p (fun j => avg p (fun k => avg w (fun i => F i j * F i k))) := by
  simp_rw [avg_swap p w]
  apply avg_congr
  intro i
  simp only [mul_avg, avg_mul, sq]

lemma avg_density_le [DecidableEq J] {p : I → ℝ} {X : I → J} {c : ℝ}
    (hc : ∀ t, atom p X t ≤ c / Fintype.card J) {f : J → ℝ} (hf : ∀ t, 0 ≤ f t) :
    avg p (fun i => f (X i)) ≤ c * avg (uniformLaw J) f := by
  rw [← avg_atom]
  unfold avg
  rw [mul_sum]
  exact sum_le_sum fun t _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa only [uniformLaw, div_eq_mul_inv] using hc t) (hf t)

end Means

section Overlap

variable {I : Type*} [Fintype I] {B : I → Type*} {w : I → ℝ}
  {L : ∀ i j, B i → B j → ℝ} {R A W : ℝ}

/-- Total normalized overlap of row `i` with all others. The diagonal is
encoded as zero. -/
def degree (w : I → ℝ) (L : ∀ i j, B i → B j → ℝ) (i : I) (x : ∀ j, B j) : ℝ :=
  avg w fun j => L i j (x i) (x j)

variable [DecidableEq I] [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]

lemma resample_coord (j : I) (f : (∀ i, B i) → ℝ) :
    avg (uniformLaw _) f =
      avg (uniformLaw _) (fun x => avg (uniformLaw (B j)) (fun t => f (Function.update x j t))) := by
  let σ : ((∀ i, B i) × B j) → ((∀ i, B i) × B j) := fun z =>
    (Function.update z.1 j z.2, z.1 j)
  have hσ : Function.Involutive σ := by
    intro z
    simp [σ, Function.update_idem]
  let e : ((∀ i, B i) × B j) ≃ ((∀ i, B i) × B j) := ⟨σ, σ, hσ, hσ⟩
  let u := uniformLaw (∀ i, B i)
  let v := uniformLaw (B j)
  calc
    _ = avg (productLaw u v) (fun z => f z.1) := by
      rw [avg_productLaw]
      exact avg_congr fun x => (avg_const (sum_uniformLaw (B j)) _).symm
    _ = avg (productLaw u v) (fun z => f (e z).1) :=
      (Equiv.sum_comp e (fun z => productLaw u v z * f z.1)).symm
    _ = _ := avg_productLaw _ _ _

lemma uniform_edge (hdiag : ∀ i a b, L i i a b = 0)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i j : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => L i j (x i) (x j)) ≤ R := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, avg_const (sum_uniformLaw _), hR]
  rw [resample_coord j]
  apply avg_le uniformLaw_nonneg (sum_uniformLaw _)
  intro x
  simp only [Function.update_of_ne hij, Function.update_self]
  exact hmean i j _

lemma uniform_cross (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hR : 0 ≤ R)
    (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (i j k : I) (hjk : j ≠ k) :
    avg (uniformLaw (∀ l, B l)) (fun x => L i j (x i) (x j) * L i k (x i) (x k)) ≤ R ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp only [hdiag, zero_mul, avg_const (sum_uniformLaw _)]
    exact sq_nonneg _
  rw [resample_coord j]
  calc
    _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => R * L i k (x i) (x k)) := by
      refine avg_mono uniformLaw_nonneg fun x => ?_
      simp only [Function.update_of_ne hij, Function.update_of_ne hjk.symm, Function.update_self,
        avg_mul]
      exact mul_le_mul_of_nonneg_right (hmean i j _) (hL i k _ _)
    _ ≤ R ^ 2 := by
      rw [mul_avg, sq]
      exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i k) hR

lemma uniform_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R) (i : I) :
    avg (uniformLaw (∀ k, B k)) (fun x => degree w L i x ^ 2) ≤ R ^ 2 + W * (A * R) := by
  unfold degree
  rw [avg_square_expand]
  refine avg_le hw hw1 fun j => ?_
  calc
    _ ≤ avg w (fun k => R ^ 2 + if k = j then A * R else 0) := by
      refine avg_mono hw fun k => ?_
      by_cases hjk : j = k
      · subst k
        rw [ite_eq_left rfl]
        refine le_add_of_nonneg_of_le (sq_nonneg _) ?_
        calc
          _ ≤ avg (uniformLaw (∀ l, B l)) (fun x => A * L i j (x i) (x j)) :=
            avg_mono uniformLaw_nonneg fun x =>
              mul_le_mul_of_nonneg_right (hLA i j _ _) (hL i j _ _)
          _ ≤ A * R := by
            rw [mul_avg]
            exact mul_le_mul_of_nonneg_left (uniform_edge hdiag hR hmean i j) hA
      · rw [ite_eq_right (Ne.symm hjk), add_zero]
        exact uniform_cross hdiag hL hR hmean i j k hjk
    _ ≤ _ := by
      rw [avg_add, avg_const hw1]
      apply add_le_add le_rfl
      simpa [avg, mul_ite] using mul_le_mul_of_nonneg_right (hwW j) (mul_nonneg hA hR)

variable {Ω : Type*} [Fintype Ω] [∀ i, DecidableEq (B i)]
  {p : Ω → ℝ} {X : ∀ i, Ω → B i} {c : ℝ}

/-- Transfer the second moment from the independent model to the given law. -/
theorem degree_second (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hwW : ∀ i, w i ≤ W) (hdiag : ∀ i a b, L i i a b = 0)
    (hL : ∀ i j a b, 0 ≤ L i j a b) (hA : 0 ≤ A) (hLA : ∀ i j a b, L i j a b ≤ A)
    (hR : 0 ≤ R) (hmean : ∀ i j a, avg (uniformLaw (B j)) (L i j a) ≤ R)
    (hc : 0 ≤ c) (hd : ∀ b, atom p (fun x i => X i x) b ≤ c / Fintype.card (∀ i, B i)) :
    avg w (fun i => avg p (fun x => degree w L i (fun j => X j x) ^ 2)) ≤
      c * (R ^ 2 + W * (A * R)) := by
  refine avg_le hw hw1 fun i => ?_
  refine (avg_density_le hd (f := fun t => degree w L i t ^ 2) (fun _ => sq_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (uniform_second hw hw1 hwW hdiag hL hA hLA hR hmean i) hc

end Overlap

/-- A constant independent of the overlap cap when the row error is small. -/
lemma second_constant {m A D χ C : ℝ} (hm : 1 ≤ m) (hA : 1 ≤ A) (hD : 1 ≤ D)
    (hχ : 0 ≤ χ) (hC : 0 ≤ C) (he : rowError m A D χ ≤ 1) :
    (1 + χ) * (3 ^ 2 + (C / m) * (A * 3)) ≤ 2 * (9 + C * 3) := by
  unfold rowError at he
  have h0 := Real.sqrt_nonneg (A / m)
  have h1 := le_mul_of_one_le_left h0 hD
  have h2 : A / m ≤ 1 := by
    have h : Real.sqrt (A / m) ≤ 1 := by linarith
    simpa using (Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 1)).mp h
  have h3 : 1 + χ ≤ 2 := by linarith
  refine mul_le_mul h3 ?_ (by positivity) (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h2 hC
  rw [show C / m * (A * 3) = C * (A / m) * 3 by ring]
  linarith

end Chowla.Entropy.Row

