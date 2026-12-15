module

public import Chowla.Paper.Interval
public import Chowla.Reverse.Local
public import Chowla.Paper.Lengths.Uniform

/-! # Comparing the real cube average with the native Gowers norm -/

public section
noncomputable section
set_option autoImplicit false
open Filter ArithmeticFunction Chowla.Reverse
open scoped Topology Classical

namespace OrdinaryChowla

/-- Both conventions count precisely the same signed-step cubes. -/
theorem intervalNorm_eq {s : ℕ} (hs : 0 < s) (H n : ℕ) :
    intervalNorm s H n = blockNorm s H n := by
  change ((∑' p : Chowla.Reverse.Cube s H, term p n) /
    Nat.card (Chowla.Reverse.Cube s H)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹) = _
  rw [tsum_fintype, ← blockNorm_pow hs H n]
  exact Real.pow_rpow_inv_natCast (blockNorm_nonneg hs H n) (by positivity)

end OrdinaryChowla

namespace Chowla
open OrdinaryChowla

theorem intervalLocal_iff :
    (∀ s : ℕ, 2 ≤ s → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ H : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
        (∑ n ∈ Finset.Ico X (2*X), intervalNorm s H n) / (X : ℝ) < ε) ↔
      LocalUniformity := by
  unfold LocalUniformity
  refine forall_congr' fun s => forall_congr' fun hs => ?_
  simp only [intervalNorm_eq (show 0 < s by omega), blockNorm]

theorem AllLengths.interval (ha : AllLengths) (s : ℕ) (hs : 2 ≤ s)
    (H : ℕ → ℕ) (hg : Tendsto H atTop atTop) (hle : ∀ᶠ X in atTop, H X ≤ X) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Finset.Ico X (2*X), intervalNorm s (H X) n) / (X : ℝ))
      atTop (𝓝 0) := by
  simp only [intervalNorm_eq (show 0 < s by omega), blockNorm]
  exact ha.tendsto hs H hg hle

end Chowla
