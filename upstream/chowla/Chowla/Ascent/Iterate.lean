module

public import Chowla.Ascent.AverageStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Choose

/-! # Iteration over a consecutive set of prime stages -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Chowla.Ascent.State

variable {Q j l : ℕ} {B₀ ε : ℝ} (s : Bins.Supply Q)

/-- The arithmetic parameters of a whole segment are deterministic. -/
structure Across (z z' : State) (j l : ℕ) (x : Label (s.segment j l)) : Prop where
  height : z'.H = s.factor j l x * z.H
  time : z'.T = s.factor j l x * z.T
  weight : ∀ n, z'.w.W n = z.w.W n * Fixed.L (chosen (s.segment j l) x) n

theorem across_zero (z : State) (j : ℕ) (x : Label (s.segment j 0)) :
    Across s z z j 0 x := by
  refine ⟨by rw [s.factor_zero, one_mul], by rw [s.factor_zero, one_mul], fun n => ?_⟩
  simp [Fixed.L]

theorem across_succ {z y z' : State} {x : Label (s.segment j (l+1))}
    (h : Across s z y j l (s.split j l x).1)
    (h' : Advances s y z' (l+j) (s.split j l x).2) :
    Across s z z' j (l+1) x := by
  refine ⟨?_, ?_, fun n => ?_⟩
  · rw [h'.height, h.height, s.factor_succ, mul_assoc]
  · rw [h'.time, h.time, s.factor_succ, mul_assoc]
  rw [h'.weight, h.weight, s.weight_succ, mul_assoc]

variable (u : Cut) {Y : Type*} [Fintype Y] (p : Y → ℝ) (Z : Y → State)

/-- An arbitrary prefix can remain fixed as the second label of the
new words. This retains one common earlier code across all suffixes. -/
theorem run (hQ : Large Q) (hb : 1 ≤ B₀) (hb' : B₀ ≤ Sample.cap₀ Q)
    (hl : l+j ≤ m Q) (hp : ∀ y, 0 ≤ p y) (hn : ∑ y, p y = 1)
    (hz : ∀ y, (Z y).Valid Q B₀ j)
    (he : √(∑ y, p y * (Z y).error u) ≤ e Q ε j) :
    ∃ Z' : Label (s.segment j l) → Y → State,
      (∀ x y, (Z' x y).Valid Q B₀ (l+j)) ∧
      (∀ x y, Across s (Z y) (Z' x y) j l x) ∧
      √(∑ x, prior (s.segment j l) x * ∑ y, p y * (Z' x y).error u) ≤ e Q ε (l+j) := by
  induction l with
  | zero =>
    refine ⟨fun _ y => Z y, fun x y => by simpa only [zero_add] using hz y,
      fun x y => across_zero s (Z y) j x, ?_⟩
    rwa [← sum_mul, StageBins.prior_sum, one_mul, zero_add]
  | succ l ih =>
    obtain ⟨z, hv, ha, herr⟩ := ih (by omega)
    let A := Label (s.segment j l)
    let p' (i : A × Y) := prior (s.segment j l) i.1 * p i.2
    let Z₁ (i : A × Y) := z i.1 i.2
    have hp' (i) : 0 ≤ p' i := mul_nonneg (StageBins.prior_nonneg _ _) (hp _)
    have hn' : ∑ i, p' i = 1 := by
      simp only [p', Fintype.sum_prod_type, ← mul_sum, hn, mul_one]
      exact StageBins.prior_sum (s.segment j l)
    have he' : √(∑ i, p' i * (Z₁ i).error u) ≤ e Q ε (l+j) := by
      simpa only [p', Z₁, Fintype.sum_prod_type, mul_assoc, ← mul_sum] using herr
    obtain ⟨Z₂, hv₂, ha₂, he₂⟩ := next_many s u p' Z₁ hQ hb hb' (j := l+j)
      (by omega) hp' hn' (fun i => hv i.1 i.2) he'
    let Z₃ := fun (x : Label (s.segment j (l+1))) y =>
      Z₂ ((s.split j l x).1, y) (s.split j l x).2
    refine ⟨Z₃, ?_, ?_, ?_⟩
    · intro x y
      rw [Nat.succ_add]
      exact hv₂ _ _
    · exact fun x y => across_succ s (ha _ _) (ha₂ ((s.split j l x).1, y) _)
    · rw [Nat.succ_add, s.sum_succ j l (fun i t => ∑ y, p y * (Z₂ (i,y) t).error u)]
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) he₂
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => ?_
      simp only [p', mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun y _ => sum_congr rfl fun t _ => by ring

end Chowla.Ascent.State
