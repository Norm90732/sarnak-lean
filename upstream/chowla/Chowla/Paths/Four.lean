module

public import Chowla.Paths.Detect
public import Chowla.Paths.Prune
public import Chowla.Paths.Eigen

/-! # The four-step path lemma for the original graph

The retained high-degree set is used as the set of permitted endpoints.
Intermediate vertices can run over the original graph, since the later
layer restriction controls exactly the paths that leave the selected layers.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {T : α → α → ℝ} {w d C ε r κ σ v h : ℝ}

theorem edges_two_rect (h : Bounds w T) (s t : Finset α) :
    edges w (two w T) s t = avg w univ (fun z => deg w T z s * deg w T z t) := by
  unfold edges
  simp_rw [deg_two h]
  unfold step
  rw [avg_comm w s univ (fun x z => T x z * deg w T z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w T z t) (h.symm x z)).trans (avg_mul _ _ _ _)

theorem two_mass_lower (ht : Bounds w T) (hm : 0 < mass w (univ : Finset α))
    {A : Finset α} (hd : 0 ≤ d)
    (he : 2 * d * mass w (univ : Finset α) ≤ edges w T A A) :
    4 * d ^ 2 * mass w (univ : Finset α) ≤ edges w (two w T) A A := by
  have he' := he.trans (ht.edges_mono (subset_univ A) (Subset.refl _))
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hm.le) he' 2
  have hc := hs.trans (avg_sq_le w univ (fun x => deg w T x A))
  rw [edges_two_rect ht]
  simp only [sq] at hc
  exact le_of_mul_le_mul_left (by linarith) hm

theorem dense_endpoint (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm : 0 < mass w (univ : Finset α)) (hd : 0 < d) (he : ε ≤ d)
    (hr : r ^ 2 ≤ d ^ 2)
    (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ) :
    ∃ A : Finset α, d ^ 3 / C ≤ edges w (two w T) A A - r ^ 2 * mass w A ∧
      ∀ x ∈ A, d ≤ deg w T x A := by
  obtain ⟨A, _, hA, hdeg⟩ := prune ht hw hd.le univ
  have hm' : d ≤ C * mass w (univ : Finset α) := by
    apply le_of_mul_le_mul_right _ hm
    linarith [hcomp.square ht.hw univ, mul_le_mul_of_nonneg_right he hm.le, mul_pos hd hm]
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hl : d ^ 3 / C ≤ d ^ 2 * mass w (univ : Finset α) := by
    rw [div_le_iff₀ hC]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg d)]
  have hl' := two_mass_lower (A := A) ht hm hd.le (by linarith [mul_pos hd hm])
  refine ⟨A, ?_, hdeg⟩
  have hr' := mul_le_mul hr (mass_mono ht.hw (subset_univ A)) (mass_nonneg ht.hw _) (sq_nonneg _)
  linarith [mul_nonneg (sq_nonneg d) hm.le]

/-- Explicit forms of the two thresholds in the path lemma. The first is
independent of the test-set threshold σ. -/
def kappa (C d : ℝ) := (d ^ 3 / C) ^ 2 / (8 * (2 + 4 * C) ^ 2)

def pairThreshold (κ σ : ℝ) := κ * σ ^ 2 / 100

def pathThreshold (κ σ : ℝ) := (κ * pairThreshold κ σ * σ ^ 2 / 8) ^ 2 / 2

theorem kappa_pos (hc : 0 < C) (hd : 0 < d) : 0 < kappa C d := by
  unfold kappa; positivity

theorem pairThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pairThreshold κ σ := by
  unfold pairThreshold; positivity

theorem pathThreshold_pos (hk : 0 < κ) (hs : 0 < σ) : 0 < pathThreshold κ σ := by
  unfold pathThreshold
  have := pairThreshold_pos hk hs
  positivity

theorem kappa_eq (hc : 0 < C) (d : ℝ) :
    (4 * kappa C d + 4 * kappa C d) * (2 + 4 * C) ^ 2 = (d ^ 3 / C) ^ 2 := by
  unfold kappa
  have hp : 8 * (2 + 4 * C) ^ 2 ≠ 0 := by positivity
  linarith [div_mul_cancel₀ ((d ^ 3 / C) ^ 2) hp]

/-- A.25. Every vertex of the returned set also has degree at least d.
Taking d = δ/8 gives the density normalization of the manuscript. -/
theorem four_step (ht : Bounds w T) (hw : 0 < w) (hcomp : Majorant w C ε T)
    (hm0 : 0 < mass w (univ : Finset α)) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdens : 8 * d * mass w (univ : Finset α) ≤ edges w T univ univ)
    (hr : 0 < r) (hrd : r ^ 2 ≤ d ^ 2) (he : ε ≤ d)
    (he₁ : 2 * ε ≤ r ^ 2) (he₂ : 8 * C * ε ≤ r ^ 4) (hs : 0 < σ)
    (he₃ : 64 * C * r ^ 2 ≤ kappa C d * pairThreshold (kappa C d) σ * σ ^ 2) :
    ∃ U : Finset α, kappa C d ≤ mass w U ∧ (∀ x ∈ U, d ≤ deg w T x univ) ∧
      PathBound w T U σ (pathThreshold (kappa C d) σ) := by
  classical
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hcomp.Cpos
  have hk := kappa_pos hc hd
  obtain ⟨A, hA, hdeg⟩ := dense_endpoint ht hw hcomp hm0 hd he hrd hdens
  let F := frameOfSymmetric hw ht.symm
  have hvs : 100 * pairThreshold (kappa C d) σ ≤ kappa C d * σ ^ 2 := by
    unfold pairThreshold; linarith
  obtain ⟨U,hU,hU',hp⟩ := F.paths ht hcomp hm A hr he₁ he₂ (by positivity) hA
    hk hk.le (kappa_eq hc d).le hs (pairThreshold_pos hk hs).le hvs he₃
  exact ⟨U, hU', fun x hx => (hdeg x (hU hx)).trans (ht.deg_mono x (subset_univ A)), hp⟩

end Chowla.Paths
