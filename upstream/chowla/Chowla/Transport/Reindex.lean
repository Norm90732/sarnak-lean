module

public import Chowla.Transport.ReverseAffine
public import Chowla.Transport.IntegerAffine

/-! # Independent affine changes of the two factors -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport
open Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s p P D q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r a : Orbit F.realification} {N : ℝ}

lemma Gridded.reindex (h : Gridded F e q r) (u v : ℕ) :
    Gridded F e q (F.realification.polynomialOrbitSubstitute
      (affineSub u v) (affine_degree u v) r) := by
  intro α i
  rw [F.realification.polynomialOrbitSubstitute_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (affine_integral u v α β).mul (h β i)

theorem Quality.extend (h : Quality F e N D a r) (hN : 1 ≤ N)
    (hP : 0 < P) (hp : p ∈ primes P) (b : Fin p) (u v : ℕ) :
    Quality F e (P*N) (affineCost s D)
      (reverse F.realification p b a)
      (F.realification.polynomialOrbitSubstitute (affineSub u v) (affine_degree u v) r) := by
  obtain ⟨ha,q,hq,hd,hr⟩ := h
  exact ⟨ha.inverse_progression hN hP hp b,q,hq,hd.trans (affineCost_ge s D),hr.reindex u v⟩

end Chowla.Transport
