module

public import Chowla.Ascent.Iterate
public import Chowla.Ascent.Initial

/-! # Two compatible terminal collections from the same recursion -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

theorem two_cuts {B₀ : ℝ} (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (z : State) (hv : z.Valid Q B₀ 0) (he : √(z.error u) ≤ e Q ε 0) :
    ∃ (y : Pre s → State) (x : Post s → Pre s → State),
      (∀ b, (y b).Valid Q B₀ (h Q)) ∧
      (∀ b, State.Across s z (y b) 0 (h Q) b) ∧
      √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) ∧
      (∀ j b, (x j b).Valid Q B₀ (m Q)) ∧
      (∀ j b, State.Across s (y b) (x j b) (h Q) (m Q-h Q) j) ∧
      √(∑ j, prior (s.segment (h Q) (m Q-h Q)) j *
        ∑ b, prior (s.block (h Q)) b * (x j b).error u) ≤ e Q ε (m Q) := by
  obtain ⟨Y,hy,ha,hE⟩ := State.run s u (fun _ : Unit => 1) (fun _ => z)
    hQ hb hb' (j := 0) (l := h Q) (ε := ε) hQ.hm
    (fun _ => zero_le_one) (by simp) (fun _ => hv) (by simpa)
  let y : Pre s → State := fun b => Y b ()
  have hY (b) : (y b).Valid Q B₀ (h Q) := hy b ()
  have hE' : √(∑ b, prior (s.block (h Q)) b * (y b).error u) ≤ e Q ε (h Q) := by
    simp only [Fintype.sum_unique, one_mul] at hE
    exact hE
  obtain ⟨x,hx,ht,hE₂⟩ := State.run s u (prior (s.block (h Q))) y
    hQ hb hb' (l := m Q-h Q) (Nat.sub_add_cancel hQ.hm).le
    (StageBins.prior_nonneg _) (StageBins.prior_sum _) hY hE'
  rw [Nat.sub_add_cancel hQ.hm] at hx hE₂
  exact ⟨y,x,hY,(fun b => ha b ()),hE',hx,ht,hE₂⟩

end Chowla.Ascent
