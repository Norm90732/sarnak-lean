module

public import Chowla.LocalLift.Orbit

/-! # Passing through a central quotient

The only averaging property used for the global comparison is that a
single constant translate dominates the averaged test along a fixed
global trajectory. The chosen translate may depend on that trajectory.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift
open scoped BigOperators
open LocalSieve
open Transport (Action)
open Minimax (length)

universe u
variable {G J J' : Type*} {X Y : Type u}
  [Group G] [Group J] [Group J']
  {N Q K p M : ℕ} {g : G} {L : Action G} {b : Fin p} {ε : ℝ}

namespace Orbit

variable {D : Orbit G J X} {D' : Orbit G J' Y}

structure Central (D : Orbit G J X) (D' : Orbit G J' Y) (M : ℕ) where
  map : J →* J'
  onto : Function.Surjective map
  proj : ∀ h, D'.π (map h) = D.π h
  q : X → Y
  agrees : ∀ h n, D'.read (map h) n = q (D.read h n)
  metric : QuotientMetric M D.d D'.d q

theorem Central.transfer (c : Central D D' M) (hk : Q * (M+1) ≤ K)
    (F A : ℕ → X → ℂ) (hA : Allowed N Q D.d A)
    (invariant : ∀ n < N, ∀ x y, c.q x = c.q y → A n x = A n y)
    (translate : ∀ u, D.π u = g → ∃ v, D.π v = g ∧ overall N A (D.read u) ≤ overall N F (D.read v))
    (h : J) (hh : D.π h = L p b g)
    (hgap : along N b F (D.read h) ≤ along N b A (D.read h) + ε) :
    (D.problem L g N Q).Transfer (D'.problem L g N K) N b F (D.read h) ε := by
  classical
  have hq : Function.Surjective c.q := by
    intro x
    obtain ⟨a,_,ha,_,_⟩ := c.metric x x 1 zero_lt_one
    exact ⟨a,ha⟩
  let G' := fun n y => A n (Function.surjInv hq y)
  have he : ∀ n < N, ∀ x, G' n (c.q x) = A n x :=
    fun n hn x => invariant n hn _ _ (Function.surjInv_eq hq _)
  have hag (n : ℕ) (hn : n < N) (u : J) (i : ℕ) :
      G' n (D'.read (c.map u) i) = A n (D.read u i) := by
    rw [c.agrees]
    exact he n hn _
  refine ⟨G',quotient c.q G' hA he c.metric D'.nonneg hk,
    D'.read (c.map h),⟨c.map h,(c.proj h).trans hh,rfl⟩,?_,?_⟩
  · refine hgap.trans_eq (congrArg (· + ε) ?_)
    exact expect_congr rfl fun i hi =>
      congrArg Complex.re (hag _ (Minimax.lt_length.mp (mem_range.mp hi)) h i).symm
  · rintro a ha - ⟨u',hu',rfl⟩
    obtain ⟨u,rfl⟩ := c.onto u'
    obtain ⟨v,hv,hle⟩ := translate u ((c.proj u).symm.trans hu')
    refine (le_of_eq ?_).trans (hle.trans (ha (D.read v) ⟨v,hv,rfl⟩))
    exact expect_congr rfl fun n hn => congrArg Complex.re (hag n (mem_range.mp hn) u n)

end Orbit
end Chowla.LocalLift
