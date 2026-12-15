module

public import Chowla.Lift.Core
public import Chowla.Lift.Reciprocal

/-! # The coefficient bound by reversed location mixing -/

@[expose] public section

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {X ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S : Finset α} {Y Q u μ D η A ε : ℝ} {d : ℕ}

/-- Location mixing applied to a bounded perturbation of the reciprocal
configuration, with the prime labels reversed. -/
def SpatialMix (E : Edges α) (V : Finset α) (X : α → ℝ) (P : Finset ℕ)
    (Y Q D η A : ℝ) : Prop :=
  ∀ S ⊆ V, ∀ (v : α → ℝ) (s : ℝ), Y⁻¹ ≤ s → s ≤ 1 →
    (∀ x ∈ S, Y/10 ≤ v x ∧ v x ≤ 10*Y ∧ |v x - Y^2 / X x| ≤ D) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y → |q * v x - p * v y| ≤ s * Q) →
    countEdges E S S ≤ (η + A * s) * Y * (P.card : ℝ)^2

def gain (d : ℕ) (A μ : ℝ) : ℝ := (1 + 2 * A / μ) * 4^d

theorem gain_ge (hA : 0 ≤ A) (hμ : 0 < μ) (d : ℕ) : 1 ≤ gain d A μ := by
  unfold gain
  exact one_le_mul_of_one_le_of_one_le
    (by linarith [show 0 ≤ 2 * A / μ by positivity])
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))

theorem Positions.magnitude (h : Positions E X P Y Q) (hρ : RealEdges E V ρ d ε)
    (hε : 0 ≤ ε) (hd : 0 < d) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card) (hS : S ⊆ V)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    |u| ≤ gain d A μ * Y * (ε/Q^d) := by
  have hY := h.ypos
  have hQ := h.qpos
  have hD : 0 ≤ ε/Q^d := by positivity
  have hbase : Y * (ε/Q^d) ≤ gain d A μ * Y * (ε/Q^d) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hY.le (gain_ge hA hμ _)) hD
  by_cases hub : |u| ≤ Y * (ε/Q^d)
  · exact hub.trans hbase
  have hbig := lt_of_not_ge hub
  have hup := (mul_nonneg hY.le hD).trans_lt hbig
  let f := normalized X ρ Y u d
  let v := fun x => Y * f x
  let k := (4:ℝ)^d * Y * (ε/Q^d)
  let s := max Y⁻¹ (k/|u|)
  have hk : 0 ≤ k := by unfold k; positivity
  have hfinal : gain d A μ * Y * (ε/Q^d) = (1 + 2*A/μ) * k := by
    unfold gain k; ring
  have hlow : 1 ≤ 1 + 2*A/μ := by linarith [show 0 ≤ 2*A/μ by positivity]
  by_cases hs : 1 < k/|u|
  · rw [hfinal]
    have hlt : |u| < k := by simpa using (lt_div_iff₀ hup).mp hs
    exact hlt.le.trans (le_mul_of_one_le_left hk hlow)
  have hle : s ≤ 1 := max_le (inv_le_one_of_one_le₀ h.hY) (le_of_not_gt hs)
  have facts : ∀ x ∈ S, (f x)^d = ρ x / u ∧ 1/4 ≤ f x ∧ f x ≤ 2 ∧
      |v x - Y^2 / X x| ≤ width d :=
    fun x hx => h.normalized_facts hd hlarge (relative_error hY hbig hD (hu x hx))
  have hm := hmix S hS v s (le_max_left _ _) hle
    (fun x hx => by
      obtain ⟨_,h1,h2,h3⟩ := facts x hx
      refine ⟨?_,?_,h3⟩
      · unfold v; nlinarith
      · unfold v; nlinarith)
    (by
      intro x hx y hy p q he
      obtain ⟨h1,h2,_⟩ := facts x hx
      obtain ⟨h3,h4,_⟩ := facts y hy
      exact (h.normalized_edge he hd h1 h3 h2 h4 (hρ (hS hx) (hS hy) he)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ.le))
  have hmin : μ ≤ η + A*s :=
    le_of_mul_le_mul_right (le_of_mul_le_mul_right (hedges.trans hm) (by positivity)) hY
  have hsum : A*s ≤ A/Y + A*(k/|u|) := by
    rw [div_eq_mul_inv A Y, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ hA
    exact max_le (le_add_of_nonneg_right (by positivity))
      (le_add_of_nonneg_left (by positivity))
  have hlast : μ/2 ≤ A * k / |u| := by rw [mul_div_assoc]; linarith
  rw [hfinal, add_mul, one_mul]
  apply le_add_of_nonneg_of_le hk
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀ hμ).mpr (by linarith [(le_div_iff₀ hup).mp hlast])

end
end Chowla.Lift
