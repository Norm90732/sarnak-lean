module

public import Chowla.Transport.IntegralAffine

/-! # Rational grids under arbitrary integral affine changes -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial

namespace Chowla.Transport

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s q : ℕ} {F : NilpotentLieFiltration L s} {e : Basis ι ℚ L}
    {r : Orbit F.realification}

def intSub (a c : ℤ) (i : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C (c:ℚ) + MvPolynomial.C (a:ℚ) * MvPolynomial.X i

lemma int_degree (a c : ℤ) (i : Unit) :
    intSub a c i ∈ weightedSupportLE (fun _ : Unit => 1) 1 := by
  apply Submodule.add_mem
  · exact weightedSupportLE_C _ _ _
  · simpa only [zero_add] using weightedSupportLE_mul
      (weightedSupportLE_C (fun _ : Unit => 1) 0 (a:ℚ)) (weightedSupportLE_X _ i)

def intAffine (F : NilpotentLieFiltration L s) (a c : ℤ) : Orbit F →* Orbit F :=
  F.polynomialOrbitSubstitute (intSub a c) (int_degree a c)

lemma intAffine_eval (a c : ℤ) (g : Orbit F) (n : ℤ) :
    F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => n) (intAffine F a c g) =
      F.polynomialOrbitEval (fun _ : Unit => 1) (fun _ => c+a*n) g := by
  apply F.polynomialOrbitSubstitute_eval
  intro i
  simp [intSub]

lemma intAffine_log (a c : ℤ) (g : Orbit F) :
    (intAffine F a c g).log = substitute (intSub a c) g.log :=
  F.polynomialOrbitSubstitute_log _ _ _

lemma intSub_whole (a c : ℤ) (α β : Unit →₀ ℕ) :
    Whole (((MvPolynomial.aeval (R := ℚ) (intSub a c)
      (MvPolynomial.monomial β 1)).coeff α : ℚ) : ℝ) := by
  have hm : MvPolynomial.monomial β (1:ℚ) = MvPolynomial.X () ^ deg β := by
    rw [MvPolynomial.X_pow_eq_monomial]
    exact congrArg (fun a => MvPolynomial.monomial a (1:ℚ)) (monoIndex_deg β).symm
  let f : MvPolynomial Unit ℤ := MvPolynomial.C c + MvPolynomial.C a * MvPolynomial.X ()
  have hf : MvPolynomial.map (Int.castRingHom ℚ) f = intSub a c () := by
    simp [f, intSub]
  rw [hm, map_pow, MvPolynomial.aeval_X, ← hf, ← map_pow, MvPolynomial.coeff_map]
  exact ⟨(f ^ deg β).coeff α, by simp⟩

lemma Gridded.intAffine (h : Gridded F e q r) (a c : ℤ) :
    Gridded F e q (Transport.intAffine F.realification a c r) := by
  intro α i
  rw [intAffine_log, coefficients_substitute]
  simp only [realCoords, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
  apply Whole.sum
  intro β _
  rw [map_rat_smul, Finsupp.smul_apply, Rat.smul_def, mul_left_comm]
  exact (intSub_whole a c α β).mul (h β i)

end Chowla.Transport
