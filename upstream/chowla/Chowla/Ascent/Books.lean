module

public import Chowla.Ascent.Finish
public import Chowla.Sample.Construction

/-! # Two compatible small dictionaries for composite and prime recovery -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
open scoped Topology
namespace Chowla.Ascent

variable {Q : ℕ} {ε : ℝ} (s : Bins.Supply Q) (u : Cut)

/-- Run the paired-prime construction to the two specified cuts. -/
theorem books (hQ : Large Q) (hseed : Sample.Seed u 128 ε Q) :
    Nonempty (Books s u ε) := by
  obtain ⟨A,U,V,hs,a,hv,he⟩ := start_of_seed u hQ hseed
  obtain ⟨y,x,hy,ha,hE,hx,ht,hE₂⟩ := two_cuts s u hQ hs.capLo hs.capHi (start hs a) hv he
  have hyH (b) : (y b).H = H s b :=
    (ha b).height.trans (Nat.mul_comm _ _)
  have hyT (b) : (y b).T = T s b :=
    (ha b).time.trans (Nat.mul_comm _ _)
  have hyW (b n) : (y b).w.W n = old s A U V b n := (ha b).weight n
  have hxH (j b) : (x j b).H = P s j * H s b :=
    (ht j b).height.trans (congrArg (_ * ·) (hyH b))
  have hxT (j b) : (x j b).T = P s j * T s b :=
    (ht j b).time.trans (congrArg (_ * ·) (hyT b))
  have hxW (j b n) : (x j b).w.W n = total s A U V j b n :=
    (ht j b).weight n |>.trans (congrArg (· * _) (hyW b n))
  refine ⟨⟨A,U,V,hs,(fun b => (y b).code (hyH b)),
    (fun j b => (x j b).code (hxH j b)), ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro b
    exact (hy b).low.trans_eq (hyH b)
  · intro b
    rw [State.code_cost]
    simpa only [hyH b] using (hy b).cost
  · intro j b
    rw [State.code_cost]
    simpa only [hxH j b] using (hx j b).cost
  · intro ξ hξ
    refine eventually_sq ?_ hE hξ
    exact tendsto_finsetSum _ fun b _ =>
      ((y b).tendsto_code u (hyH b) (hyT b) (hyW b)).const_mul _
  · intro ξ hξ
    refine eventually_sq ?_ hE₂ hξ
    exact tendsto_finsetSum _ fun j _ =>
      (tendsto_finsetSum _ fun b _ =>
        ((x j b).tendsto_code u (hxH j b) (hxT j b) (hxW j b)).const_mul _).const_mul _

/-- Independent choices of slots are permitted at every sufficiently large scale. -/
theorem books_eventually (u : Cut) :
    ∃ ε : ℕ → ℝ, (∀ Q, 0 < ε Q) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ Q : ℕ in atTop, ∀ s : Bins.Supply Q, Nonempty (Books s u (ε Q)) := by
  obtain ⟨ε,hε,ht,he⟩ := Sample.seeds u 128
  refine ⟨ε,hε,ht,?_⟩
  filter_upwards [he, large] with Q hseed hQ
  exact fun s => books s u hQ hseed

end Chowla.Ascent
