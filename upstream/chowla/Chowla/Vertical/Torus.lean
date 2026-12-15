module

public import Chowla.Vertical.Circle
public import OAI.Combinatorics.Progressions.Estimates.UniformCommutingCircleDecomposition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A polynomial-size Fejér expansion on a fixed-dimensional central torus

The frequencies and the indexing set work simultaneously for all
observables with the prescribed bounds. Each summand inherits every
equivariance commuting with the torus action.
-/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]

def height (d : ℕ) (O δ : ℝ) := cap O (δ / (d+1))

theorem height_pos (d : ℕ) {O δ : ℝ} (h : 0 ≤ O) (hδ : 0 < δ) :
    0 < height d O δ := cap_pos h (by positivity)

/-- The frequency bound is cubic in the Lipschitz constant, the orbit
speed, and the inverse tolerance. The number of summands is at most
the frequency bound raised to twice the torus dimension. -/
theorem torus (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (J : Type) (inst : Fintype J), letI := inst
      ∃ (ν : J → ι → ℤ) (V : J → (X → ℂ) → X → ℂ),
        (Fintype.card J : ℝ) ≤
          (height (Fintype.card ι) (L * (D:ℝ)) δ)^(2 * Fintype.card ι) ∧
        (∀ j i, |(ν j i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) δ) ∧
        ∀ f : X → ℂ, LipschitzWith L f → (∀ y, ‖f y‖ ≤ 1) →
          (∀ j, LipschitzWith L (V j f) ∧ ∀ y, ‖V j f y‖ ≤ 1) ∧
          (∀ j i (t : Angle) y, V j f ((A i).act t y) = character (ν j i • t) * V j f y) ∧
          (∀ (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
            (∀ y, f (g y) = z * f y) → ∀ j y, V j f (g y) = z * V j f y) ∧
          ∀ y, ‖(∑ j, V j f y) - f y‖ ≤ δ := by
  classical
  let s := (univ : Finset ι).toList
  have hs : s.length = Fintype.card ι := by simp [s]
  have hi (i : ι) : ∃ t : Fin s.length, s.get t = i :=
    List.mem_iff_get.mp (by simp [s])
  choose u hu using hi
  let O := (L:ℝ)*D
  have hO : 0 ≤ O := mul_nonneg L.coe_nonneg D.coe_nonneg
  let ε := δ / (s.length + 1)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN,hcut,hcap⟩ := exists_fejer_cutoff hO hε
  have hmax : (N:ℝ) ≤ height (Fintype.card ι) O δ := by rw [←hs]; exact hcap
  let J := Fin s.length → FejerChoice N
  let ν (j : J) (i : ι) := -(j (u i) : ℤ)
  let V (j : J) := iteratedCircleComponent N A s (fun r => (j r : ℤ))
  refine ⟨J,inferInstance,ν,V,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_fejerChoices N s.length)).trans ?_
    rw [Nat.cast_pow,hs]
    exact pow_le_pow_left₀ (Nat.cast_nonneg N) hmax _
  · intro j i
    have h : |(j (u i) : ℤ)| < (N:ℤ) := abs_lt_of_mem_fejerFrequencies (j (u i)).property
    simp only [ν, Int.cast_neg, abs_neg]
    exact (show |((j (u i) : ℤ):ℝ)| ≤ N by exact_mod_cast h.le).trans hmax
  · intro f hf hb
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      refine ⟨iteratedCircleComponent_lipschitz hN A s _ hf, ?_⟩
      have h := iteratedCircleComponent_norm_le hN A s (fun r => (j r : ℤ)) (B:=1)
        (f:=f) (by simpa using hb)
      simpa only [NNReal.coe_one] using h
    · intro j i t x
      have h := iteratedCircleComponent_character N A s (fun r => (j r : ℤ))
        (fun i _ j _ => hc i j) f (u i) t x
      rw [hu i] at h
      exact h
    · intro g z hg hz j
      exact iteratedCircleComponent_equivariant N A s _ g z (fun i _ => hg i) hz
    · intro y
      have hη : 0 < ε / (2*(O+1)) := by positivity
      unfold V
      rw [← iteratedCircleSmooth_eq_sum hN A s hf y]
      refine (iteratedCircleSmooth_orbit_error hN A s hf hη
        (fun i _ => hd i) y).trans ?_
      refine (mul_le_mul_of_nonneg_left (fejer_error_le_of_cutoff hO hε hN hcut)
        (Nat.cast_nonneg _)).trans ?_
      unfold ε
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith

end Chowla.Vertical
