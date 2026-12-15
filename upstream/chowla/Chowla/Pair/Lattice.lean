module

public import Chowla.Pair.LatticeModel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.LocalLift

open OAI.Erdos3
open scoped TensorProduct
open Transport (rem progression Quality)

/-- Lattice children of a subgroup comparison. The denominator range
is chosen once from u, independent of the prime, test and row data.
The same logarithmic budget q suffices for every child. -/
theorem lattice_children (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L]
      [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e n k : ℕ} {D : RationalFilteredNilmanifold L s d}
      {B : RationalFilteredNilmanifold M s e} {π : L →ₗ⁅ℚ⁆ M}
      {u : ℝ} (A : Data D B π (k+1) u), 1 ≤ u →
      ∀ {P H Q : ℕ} {ε : ℝ}, 0 < P → 0 < H → 1 ≤ Q → (Q:ℝ) ≤ Real.exp u → 0 ≤ ε →
      ∀ (K : LieSubalgebra ℚ L) {v : L}, v ∉ K → π v = 0 →
      ∀ (E : RationalFilteredNilmanifold K s n),
        E.filtration = D.filtration.restrictLieSubalgebra K → E.GeometryComplexityLE u →
        (∀ i j, rationalLogHeight (D.basis.repr (K.incl (E.basis i)) j) ≤ u) →
      ∀ (g : Paths B.filtration) (z : Paths B.filtration × Paths B.filtration),
        rem g z ∈ (A.orbit.π.comp (subgroupPaths D K)).range →
      ∀ new : Transport.Bound (Paths D.filtration), Realizes A P H new z →
      ∀ q : ℝ, (u+C)^C ≤ q →
        A.orbit.Children (progression B.filtration.realification) g (P*H) Q P
          (subgroupPaths D K) new ε ⌈Real.exp u⌉₊ (Ranked s k P H q) z := by
  obtain ⟨c,hc,hpull⟩ := Freeze.exists_pullbacks.{0,0} s
  obtain ⟨C,hC,hbudget⟩ := lattice_budget c
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ _ _ _ _ d e n k D B π u A hu P H Q ε hP hH hQ hQ' hε
    K v hv hπ E hf hE he g z hg new hr q hq
  let w := (u+c)^c
  have hu₀ : 0 ≤ u := zero_le_one.trans hu
  have huw : u ≤ w := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
    (le_self_pow₀ (by linarith : 1 ≤ u+c) (by omega : c ≠ 0))
  have hw := hu₀.trans huw
  obtain ⟨h₁,h₂⟩ := hbudget u hu
  let Q' := ⌈Real.exp (u+w+1)⌉₊
  have hQ₁ : 1 ≤ Q' := one_le_ceil_exp _
  have hQ₂ : (Q':ℝ) ≤ Real.exp q := by
    apply (ceil_exp_le_exp_add_one (by positivity : 0 ≤ u+w+1)).trans
    apply Real.exp_le_exp.mpr
    rw [show u+w+1+1 = u+w+2 by ring]
    exact h₁.trans hq
  have hN := Nat.mul_pos hP hH
  refine children_of_denominators (Q':=Q') A _ g z new hε hN hr ?_
  intro m hm hm'
  let : FiniteDimensional ℚ K := E.basis.finiteDimensional_of_finite
  let := moduleTopology ℝ (ℝ ⊗[ℚ] K)
  let : IsTopologicalAddGroup (ℝ ⊗[ℚ] K) := IsModuleTopology.isTopologicalAddGroup ℝ _
  let : T2Space (ℝ ⊗[ℚ] K) := native_t2 E
  obtain ⟨E',hfil,hbasis,hgeom,t,W,ht,ht',hW,hfun⟩ :=
    hpull E D K.incl u hu hE A.source (fun i j => he j i) m hm hm'
  have hfil' := hfil.trans hf
  have hmap (i j) : rationalLogHeight (D.basis.repr (K.incl (E'.basis i)) j) ≤ w := by
    rw [hbasis]
    exact (he i j).trans huw
  have R := ((A.mono le_rfl huw).restrict hw K hv hπ E' hfil' hgeom hmap).mono
    le_rfl (h₂.trans hq)
  have ht₁ : Q*t ≤ Q' :=
    (Nat.mul_le_mul_left Q (Nat.le_succ t)).trans (lattice_size hw hQ' ht')
  have hW₁ : Q*(W+1) ≤ Q' := lattice_size hw hQ' hW
  exact lattice_of_model A K (D.filtration.restrictLieSubalgebra K) (fun _ _ h => h)
    E' hfil' R (rem g z) hg hQ₁ hQ₂ ht ht₁ hW₁ (fun hι => hfun hι _ hN)

end Chowla.LocalLift
