module

public import Chowla.Transport.FrameBounds

/-! # Pair bounds on realified polynomial trajectories

One integer bounds the scaled smooth coefficients and the (single)
rational denominator. Rational numerators may be arbitrarily large. -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.Transport

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F}
    {e : Basis ι ℚ L} {H q D D' : ℕ} {N : ℝ}

def Slow (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ)
    (a : Orbit F.realification) : Prop :=
  ∀ α, Smooth (fun _ => deg α) N D (realCoords e (coefficients a.log α))

def Gridded (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (q : ℕ)
    (r : Orbit F.realification) : Prop :=
  ∀ α, OnGrid q (realCoords e (coefficients r.log α))

def Quality (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ) (D : ℕ) :
    Bound (Orbit F.realification) :=
  fun a r => Slow F e N D a ∧ ∃ q, 0 < q ∧ q ≤ D ∧ Gridded F e q r

variable {a r : Orbit F.realification}

lemma Slow.mono (h : Slow F e N D a) (hle : D ≤ D') : Slow F e N D' a :=
  fun α i => (h α i).trans (Nat.cast_le.mpr hle)

lemma Quality.mono (h : Quality F e N D a r) (hle : D ≤ D') :
    Quality F e N D' a r := by
  obtain ⟨hs, q, hq, hd, hg⟩ := h
  exact ⟨hs.mono hle, q, hq, hd.trans hle, hg⟩

lemma quality_one (F : NilpotentLieFiltration L s) (e : Basis ι ℚ L) (N : ℝ)
    (h : 1 ≤ D) : Quality F e N D 1 1 := by
  have hx : (1 : Orbit F.realification).log = 0 := rfl
  refine ⟨?_, 1, Nat.zero_lt_one, h, ?_⟩
  · intro α i
    simp [hx, realCoords]
  · intro α i
    simp [hx, realCoords, Whole.zero]

lemma Slow.inv (h : Slow F e N D a) : Slow F e N D a⁻¹ := by
  have he : (a⁻¹).log = -a.log := rfl
  intro α i
  simpa only [he, realCoords, map_neg, Finsupp.neg_apply, abs_neg] using h α i

lemma Gridded.inv (h : Gridded F e q r) : Gridded F e q r⁻¹ := by
  have he : (r⁻¹).log = -r.log := rfl
  intro α i
  obtain ⟨z, hz⟩ := h α i
  refine ⟨-z, ?_⟩
  simp only [he, Int.cast_neg, hz, realCoords, map_neg, Finsupp.neg_apply, mul_neg]

def coordCap (d H D : ℕ) := max (d*H*D) (coordGrid d H D)
def projectionCap (d H D : ℕ) := coordCap d (chartHeight d H) D
def pieceCap (d H D : ℕ) := coordCap d H (projectionCap d H D)

lemma smooth_le_cap (d H D : ℕ) : coordSmooth d H D ≤ (coordCap d H D : ℝ) := by
  unfold coordSmooth
  exact_mod_cast (le_max_left (d*H*D) (coordGrid d H D))

lemma grid_le_cap (d H : ℕ) (hd : q ≤ D) : coordGrid d H q ≤ coordCap d H D :=
  (Nat.mul_le_mul_left _ hd).trans (le_max_right _ _)

namespace Frame
variable [Fintype ι] [Fintype κ] (B : Frame A t k e H κ)

theorem project (hH : 1 ≤ H) (hN : 0 ≤ N) (h : Quality F e N D a r) :
    Smooth (fun _ => k) N (projectionCap (Fintype.card ι) H D) (B.chart.project a) ∧
    ∃ q, 0 < q ∧ q ≤ projectionCap (Fintype.card ι) H D ∧ OnGrid q (B.chart.project r) := by
  obtain ⟨ha, q, hq, hd, hr⟩ := h
  have hx := ha (monoIndex k)
  rw [deg_monoIndex] at hx
  have hs := B.read_smooth hH hN (Nat.cast_nonneg _) hx
  obtain ⟨m, hm, hmd, hg⟩ := B.read_grid hH hq (hr (monoIndex k))
  exact ⟨fun i => (hs i).trans (smooth_le_cap _ _ _), m, hm, hmd.trans (grid_le_cap _ _ hd), hg⟩

theorem embed (hH : 1 ≤ H) (hN : 0 ≤ N)
    {x y : Active B.weight → ℝ} (hx : Smooth (fun _ => k) N D x)
    (hq : 0 < q) (hd : q ≤ D) (hy : OnGrid q y) :
    Quality F e N (coordCap (Fintype.card ι) H D) (B.chart.embed x) (B.chart.embed y) := by
  obtain ⟨m, hm, hmd, hg⟩ := B.write_grid hH hq hy
  refine ⟨?_, m, hm, hmd.trans (grid_le_cap _ _ hd), ?_⟩
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same, deg_monoIndex]
      exact (B.write_smooth hN (Nat.cast_nonneg _) hx i).trans (smooth_le_cap _ _ _)
    · simp [Finsupp.single_eq_of_ne he, realCoords]
  · intro α i
    rw [B.chart.log_embed, coefficients_monomial]
    by_cases he : α = monoIndex k
    · rw [he, Finsupp.single_eq_same]
      exact hg i
    · simp [Finsupp.single_eq_of_ne he, realCoords, Whole.zero]

end Frame
end Chowla.Transport
