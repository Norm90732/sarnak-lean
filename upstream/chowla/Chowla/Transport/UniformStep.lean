module

public import Chowla.Transport.Quality
public import Chowla.Transport.Chain

/-! # A dimension-uniform factorization step -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {H M D D' P T W : ℕ} {N : ℝ}

def stepCost (d M : ℕ) := choicesCost d M M

variable [Fintype ι]

theorem Target.step (A : Target F) (hs : 1 ≤ s) (t k : ℕ) (hk : k ≤ s)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j))
    (hr : ∀ j : ℕ, 0 < j → j ≤ s → Recurs j P T W)
    (hN : 1 ≤ N) (hw : W < P) (hsmall : ((2:ℝ)^s + 1)*W*(M:ℝ)^2 < N)
    (hM : projectionCap (Fintype.card ι) H D ≤ M)
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : Orbit F.realification,
      Quality F e N D a r → Quality F e (P*N) (coordCap (Fintype.card ι) H M) x y →
      Quality F e N D' ((progression F.realification p b x)⁻¹ * a)
        (r * (progression F.realification p b y)⁻¹)) :
    Step (progression F.realification) A.real.group (A.real.flag t (k+1)) (A.real.flag t k)
      (Quality F e N D) (Quality F e N D') (Quality F e (P*N) (coordCap (Fintype.card ι) H M))
      P T (Fintype.card ι * M) (stepCost (Fintype.card ι) M) := by
  obtain ⟨B⟩ := frame_exists A t k hH hF hA
  have hN' : 0 ≤ N := zero_le_one.trans hN
  have hn : 0 ≤ (P:ℝ)*N := mul_nonneg (Nat.cast_nonneg _) hN'
  refine Step.mono ((B.chart.layer hs).step (d := fun _ => k)
    (A.real.group_le t k) (fun _ => hk) (l := 1) Nat.zero_lt_one (K := 0) le_rfl
    (E := M) (Nat.cast_nonneg _) hr hN (sq_nonneg (M:ℝ)) hw hsmall (D := M) ?_
    (fun p _ => A.real.progression_mem t (k+1) p)
    (fun p _ => B.chart.grade_action hs p) ?_ ?_ hres) ?_ ?_
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, sq, le_refl]
  · intro a _ r _ h
    obtain ⟨hx,q,hq,hqm,hy⟩ := B.project hH hN' h
    exact ⟨fun i => (hx i).trans (Nat.cast_le.mpr hM), q, hq, hqm.trans hM, hy⟩
  · intro x y hx q hq hqm hy
    simp only [expanded, one_pow, mul_one, mul_zero, add_zero] at hx hqm
    exact B.embed hH hn hx hq hqm hy
  · rw [one_pow, mul_one]
    exact Nat.mul_le_mul_right _ B.card
  · simp only [expanded, one_pow, mul_one, mul_zero, add_zero, stepCost, choicesCost]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) B.card)

end Chowla.Transport
