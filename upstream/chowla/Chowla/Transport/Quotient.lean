module

public import Chowla.Transport.Affine
public import Chowla.Transport.Reduction
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # A homogeneous Lie quotient as an exact transport layer -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Sieve Chowla.Law

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s t k : ℕ}
  {F : NilpotentLieFiltration L s} {A : Target F}

structure QuotientChart (A : Target F) (t k : ℕ) (ι : Type*) where
  read : L →ₗ[ℚ] (ι → ℝ)
  write : (ι → ℝ) →ₗ[ℚ] L
  ker : ∀ x ∈ A.cut t (k+1) k, read x = 0 ↔ x ∈ A.cut t k k
  mem : ∀ x, write x ∈ A.cut t (k+1) k
  split : ∀ x, read (write x) = x

namespace QuotientChart

variable (C : QuotientChart A t k ι)

def project (g : Orbit F) : ι → ℝ := C.read (coefficients g.log (monoIndex k))

def embed (x : ι → ℝ) : Orbit F :=
  NilpotentLieFiltration.polynomialOrbitOfLog
    (monomial (R := ℚ) (monoIndex k) (C.write x))
    ((F.mem_adaptedSubmodule _ _).mp (F.monomial_mem_adaptedSubmodule _ _
      (by
        rw [show Finsupp.weight (fun _ : Unit => (1:ℕ)) (monoIndex k) = k from deg_monoIndex k]
        exact A.ambient _ _ _ (C.mem x))))

lemma log_embed (x : ι → ℝ) :
    (C.embed x).log = monomial (R := ℚ) (monoIndex k) (C.write x) := rfl

lemma embed_mem (x : ι → ℝ) : C.embed x ∈ A.flag t (k+1) := by
  change (C.embed x).log ∈ polySpace (A.cut t (k+1))
  rw [C.log_embed]
  exact mono_mem _ (by rw [deg_monoIndex]; exact C.mem _)

lemma split_orbit (x : ι → ℝ) : C.project (C.embed x) = x := by
  rw [project, C.log_embed, coefficients_monomial, Finsupp.single_eq_same, C.split]

lemma vanish {x : L} (hx : x ∈ A.cut t k k) : C.read x = 0 :=
  (C.ker x (A.down _ _ _ hx)).mpr hx

lemma mul {g h : Orbit F} (hs : 1 ≤ s) (hg : g ∈ A.flag t (k+1))
    (hh : h ∈ A.flag t (k+1)) :
    C.project (g*h) = C.project g + C.project h := by
  have hz := A.flag_bch hs hg hh (monoIndex k)
  rw [deg_monoIndex] at hz
  have he := C.vanish hz
  simp only [map_sub, Finsupp.sub_apply, map_add, Finsupp.add_apply, sub_eq_zero] at he
  exact he

lemma kernel {g : Orbit F} (hg : g ∈ A.flag t (k+1)) :
    C.project g = 0 ↔ g ∈ A.flag t k := by
  rw [project, A.flag_kernel hg]
  exact C.ker _ (by simpa only [deg_monoIndex] using A.mem_flag.mp hg (monoIndex k))

def layer (hs : 1 ≤ s) : Layer (A.flag t (k+1)) (A.flag t k) ι where
  proj := C.project
  lift := C.embed
  mul _ hg _ hh := C.mul hs hg hh
  kernel _ hg := C.kernel hg
  mem := C.embed_mem
  split := C.split_orbit

lemma affine {g : Orbit F} (hg : g ∈ A.flag t (k+1)) (p : ℕ) (b : Fin p) :
    C.project (progression F p b g) = (p:ℝ)^k • C.project g := by
  have hz := C.vanish (A.homogeneous t k p b g hg)
  rw [map_sub, map_smul, sub_eq_zero] at hz
  unfold project
  rw [hz]
  ext i
  simp only [Pi.smul_apply, Rat.smul_def, Rat.cast_pow, Rat.cast_natCast, smul_eq_mul]

variable [Fintype ι]

theorem grade_action (hs : 1 ≤ s) (p : ℕ) (b : Fin p) :
    ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), Triangle (fun _ => k) p 1 0 f ∧
      ∀ g ∈ A.flag t (k+1), (C.layer hs).proj (progression F p b g) =
        f ((C.layer hs).proj g) := by
  refine ⟨(p:ℝ)^k • (LinearMap.id : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)), ⟨fun i => ?_⟩, ?_⟩
  swap
  · intro g hg
    simp only [LinearMap.smul_apply, LinearMap.id_apply]
    exact C.affine hg p b
  refine ⟨fun _ => 0, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro i
    rw [mul_zero]
    exact Whole.zero
  · intro i
    simp
  · intro x
    simp

end QuotientChart
end Chowla.Transport
