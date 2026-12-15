module

public import Chowla.Vertical.Circle
public import Chowla.Vertical.Freeze

/-! # A vertical character from a local discrepancy -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

open LocalSieve Minimax LocalLift

variable {X : Type*} [PseudoMetricSpace X]

/-- A local discrepancy supplies a single, genuine character on a long
progression inside the original line, at explicit polynomial cost. -/
theorem extract (A : IsometricCircleAction X) {D : ℝ≥0}
    (hd : ∀ t x, dist (A.act t x) x ≤ D * ‖t‖)
    {N Q p J : ℕ} {b : Fin p} (hp : p ≤ N) {F : ℕ → X → ℂ}
    (hf : Allowed N Q dist F) (h : ℕ → X) {δ : ℝ} (hδ : 0 < δ)
    (hJ : 0 < J) (hgrid : 8*(Q:ℝ) ≤ δ*J)
    (hc : δ ≤ along N b F h - along N b (family A F) h) :
    ∃ (a M q : ℕ) (k : ℤ) (v : X → ℂ), 0 < M ∧ 0 < q ∧ q ≤ Q ∧
      δ * length N b ≤ 4 * (Q:ℝ) * J * q * M ∧ (∀ t < M, a + q*t < length N b) ∧
      k ≠ 0 ∧ |(k:ℝ)| ≤ cap (Q * (D:ℝ)) (δ/4/2) ∧
      LipschitzWith (Q:ℝ≥0) v ∧ (∀ y, ‖v y‖ ≤ 1) ∧
      (∀ (t : Angle) y, v (A.act t y) = character (k • t) * v y) ∧
      (δ/4) / (2 * (cap (Q * (D:ℝ)) (δ/4/2))^2) ≤
        ‖𝔼 t ∈ range M, v (h (a+q*t))‖ := by
  obtain ⟨a,M,q,f,hM,hq,hq',hsize,hline,hl,hb,hfrozen⟩ := freeze A hp hf h hδ hJ hgrid hc
  obtain ⟨k,v,hk,hcap,hv,hunit,hchar,hbias⟩ :=
    circle_frequency A hd (nonempty_range_iff.mpr hM.ne') (fun i => h (a+q*i)) hl hb
      (div_pos hδ (by norm_num : (0:ℝ)<4)) hfrozen
  rw [NNReal.coe_natCast] at hcap hbias
  exact ⟨a,M,q,k,v,hM,hq,hq',hsize,hline,hk,hcap,hv,hunit,hchar,hbias⟩

end Chowla.Vertical
