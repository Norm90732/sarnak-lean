module

public import Chowla.Rows.Training

/-! # Averaging a family of weighted errors -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N : ℕ} {ι : Type*} {Ω : ι → ℕ → ℝ} {a b : Block N}

theorem err_average_over (u : Cut) (k : ℕ) (s : Finset ι)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => 𝔼 j ∈ s, Ω j n) a b = 𝔼 j ∈ s, err u k (Ω j) a b := by
  have he (X n) : distance (fun n => 𝔼 j ∈ s, Ω j n) n (a X n) (b X n) =
      𝔼 j ∈ s, distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp_rw [expect_mul]
    exact expect_comm _ _ _
  unfold err
  simp_rw [he]
  exact I_expect u k s
    (fun j X n => distance (Ω j) n (a X n) (b X n))
    (fun j hj => bdd_distance (hb j hj) ha hc)

theorem err_weighted (u : Cut) (k : ℕ) (s : Finset ι) (w : ι → ℝ)
    (hb : ∀ j ∈ s, Bdd fun _ n => Ω j n) (ha : One a) (hc : One b) :
    err u k (fun n => ∑ j ∈ s, w j * Ω j n) a b =
      ∑ j ∈ s, w j * err u k (Ω j) a b := by
  have he (X n) : distance (fun n => ∑ j ∈ s, w j * Ω j n) n (a X n) (b X n) =
      ∑ j ∈ s, w j * distance (Ω j) n (a X n) (b X n) := by
    unfold distance
    simp only [sum_mul, mul_assoc, mul_expect]
    exact expect_sum_comm _ _ _
  unfold err
  simp_rw [he]
  rw [I_sum u k s (fun j X n => w j * distance (Ω j) n (a X n) (b X n))
    (fun j hj => (bdd_const _).mul (bdd_distance (hb j hj) ha hc))]
  exact sum_congr rfl fun j hj => I_const_mul u k _ (bdd_distance (hb j hj) ha hc)

theorem err_scale (u : Cut) (k : ℕ) (c : ℝ) {W : ℕ → ℝ}
    (hw : Bdd fun _ n => W n) (ha : One a) (hb : One b) :
    err u k (fun n => c * W n) a b = c * err u k W a b := by
  unfold err distance
  simp only [mul_assoc, ← mul_expect]
  exact I_const_mul u k c (bdd_distance hw ha hb)

end Chowla.Rows
