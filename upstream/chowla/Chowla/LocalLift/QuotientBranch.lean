module

public import Chowla.LocalLift.Central
public import Chowla.LocalLift.Branches
public import Chowla.Vertical.Mean

/-! # The quotient branch of the local lift induction -/

@[expose] public section
noncomputable section
namespace Chowla.LocalLift.Orbit
open OAI.Erdos3.CircleFourier
open Vertical
open Transport (Action)

universe u
variable {G J J' : Type*} {X Y : Type u} [PseudoMetricSpace X]
  [Group G] [Group J] [Group J']
  {N Q K P M T : ℕ} {g : G} {L : Action G} {ε : ℝ}
  {D : Orbit G J X} {D' : Orbit G J' Y}
  {C : Problem.{u} → Prop}

def averaged (D : Orbit G J X) (L : Action G) (g : G) (N Q : ℕ)
    (A : IsometricCircleAction X) (ε : ℝ) : (D.problem L g N Q).Case :=
  fun _p b F h => along N b F h ≤ along N b (family A F) h + ε

/-- A single child, no prime exceptions, and no requirement on the
chosen translate other than constancy along each global trajectory. -/
theorem Central.branch (c : Central D D' M)
    (hmetric : D.d = dist) (A : IsometricCircleAction X)
    (horbit : ∀ x y, c.q x = c.q y → ∃ t : Angle, A.act t x = y)
    (hact : ∀ t : Angle, ∃ z : J, D.π z = 1 ∧
      ∀ u n, D.read (z*u) n = A.act t (D.read u n))
    (hk : Q * (M+1) ≤ K) (hc : C (D'.problem L g N K)) :
    (D.problem L g N Q).Branch P N ε T 0 1 C (D.averaged L g N Q A ε) := by
  refine Problem.Branch.singleton _ hc ?_
  rintro p hp b F hF - ⟨h,hh,rfl⟩ hgap
  have htest : LocalSieve.Allowed (X := X) N Q dist F := by rw [← hmetric]; exact hF
  refine c.transfer hk F (family A F) (by rw [hmetric]; exact allowed A htest)
    ?_ ?_ h hh hgap
  · intro n hn x y hxy
    obtain ⟨t,rfl⟩ := horbit x y hxy
    exact (avg_invariant A (F n) t x).symm
  · intro u hu
    obtain ⟨t,hle⟩ := overall_translate A htest (D.read u)
    obtain ⟨z,hz,ha⟩ := hact t
    refine ⟨z * u,by rw [map_mul,hz,hu,one_mul],?_⟩
    rw [show D.read (z*u) = fun n => A.act t (D.read u n) from funext (ha u)]
    exact hle

end Chowla.LocalLift.Orbit
