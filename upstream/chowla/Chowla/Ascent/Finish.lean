module

public import Chowla.Ascent.TwoCuts

/-! # Extracting actual dictionary words for a common fit -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

namespace State

variable (z : State) {h₁ : ℕ}

/-- Reindex a code after identifying its length arithmetically. -/
def code (h : z.H = h₁) : Code h₁ := h ▸ z.a

theorem code_cost (h : z.H = h₁) : (z.code h).cost = z.a.cost := by
  subst h₁
  rfl

theorem tendsto_code (u : Cut) (h : z.H = h₁)
    {t : ℕ} {W : ℕ → ℝ} (ht : z.T = t) (hw : ∀ n, z.w.W n = W n) :
    Tendsto (fun f => err u (128*t) f W (z.code h)) (fits u : Filter Obs)
      (𝓝 (z.error u)) := by
  subst h₁ t
  rw [← funext hw]
  exact tendsto_err u _ z.w.bdd z.a

end State

theorem eventually_sq {u : Cut} {F : Obs → ℝ} {r e : ℝ}
    (ht : Tendsto F (fits u : Filter Obs) (𝓝 r)) (h : √r ≤ e) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ f in (fits u : Filter Obs), F f ≤ e^2 + ξ := by
  have hr := (Real.sqrt_le_left ((Real.sqrt_nonneg _).trans h)).mp h
  exact (ht.eventually (gt_mem_nhds (hr.trans_lt (lt_add_of_pos_right _ hξ)))).mono
    (fun _ he => le_of_lt he)

end Chowla.Ascent
