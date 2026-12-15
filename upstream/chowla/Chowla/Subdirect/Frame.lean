module

public import Chowla.Subdirect.Alternatives

/-! # Bounded splitting at the first two commutator layers -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule Module OAI.Erdos3

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s m H : ℕ}
  {e : Basis (Fin m) ℚ L} {U V : Submodule ℚ L}

/-- In a nonabelian nilpotent Lie algebra the first two commutator
    layers are distinct. -/
theorem comm_not_le_next (hnil : layer L s = ⊥)
    (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0) :
    ¬ comm L ≤ (layer L 2).toSubmodule := by
  intro he
  have hstep : layer L 1 ≤ layer L 2 := he
  have hle (n : ℕ) : layer L 1 ≤ layer L n := by
    induction n with
    | zero => exact le_top
    | succ n ih =>
      refine hstep.trans ?_
      change layer L (1+1) ≤ layer L (n+1)
      rw [layer, layer, lowerCentralSeries_succ, lowerCentralSeries_succ _ _ _ n]
      exact LieSubmodule.mono_lie_right _ ih
  obtain ⟨x,y,hxy⟩ := hna
  have h := hle s (show ⁅x,y⁆ ∈ layer L 1 from mem_comm _ _)
  rw [hnil, LieSubmodule.mem_bot] at h
  exact hxy h

/-- In the basis b the first k coordinates describe the abelianization,
    and coordinate k vanishes on the third term of the lower central series. -/
structure Frame (L : Type*) [LieRing L] [LieAlgebra ℚ L] (m : ℕ) where
  b : Basis (Fin m) ℚ L
  k : ℕ
  hk : k < m
  first : comm L = basisTail b k
  second : (layer L 2).toSubmodule ≤ basisTail b (k+1)

theorem frame_exists (hnil : layer L s = ⊥) (hna : ∃ x y : L, ⁅x,y⁆ ≠ 0)
    (hc : ∀ i j k, RationalHeightLE (lieStructureConstants e i j k) H) :
    ∃ F : Frame L m, ∀ i, F.b i ∈ small e (lieCoordinateHeight m H 2) := by
  let P := fun i : Fin 2 => (layer L (i.val+1)).toSubmodule
  have hP : Antitone P := by
    intro i j hij
    exact antitone_lowerCentralSeries ℚ L L (Nat.succ_le_succ hij)
  have hgen (i : Fin 2) : Generated e (P i) (lieCoordinateHeight m H 2) :=
    (layer_generated e hc (i.val+1)).mono (lieCoordinateHeight_mono_length _ _ (by omega))
  obtain ⟨b,k,hb,hk,he⟩ := bounded_flag e (lieCoordinateHeight_pos _ _ _) P hP hgen
  have h₀ : comm L = basisTail b (k 0) := he 0
  have h₁ : (layer L 2).toSubmodule = basisTail b (k 1) := he 1
  have hlt : k 0 < k 1 := by
    by_contra! hn
    apply comm_not_le_next hnil hna
    rw [h₀,h₁]
    exact basisTail_antitone b hn
  refine ⟨⟨b,k 0,hlt.trans_le (hk 1),h₀,?_⟩,hb⟩
  rw [h₁]
  exact basisTail_antitone b hlt

namespace Frame

variable (F : Frame L m)

/-- Index of the chosen commutator coordinate. -/
def central : Fin m := ⟨F.k,F.hk⟩

/-- Initial coordinates in the adapted basis. -/
def index (i : Fin F.k) : Fin m := i.castLE F.hk.le

def horizontal : L →ₗ[ℚ] (Fin F.k → ℚ) :=
  LinearMap.pi fun i => F.b.coord (F.index i)

def vertical : L →ₗ[ℚ] ℚ := F.b.coord F.central

theorem horizontal_kernel : LinearMap.ker F.horizontal = comm L := by
  rw [F.first]
  ext x
  constructor
  · intro h i hi
    exact congrFun (show F.horizontal x = 0 from h) ⟨i.val,hi⟩
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h _ i.isLt

theorem horizontal_bracket (x y : L) : F.horizontal ⁅x,y⁆ = 0 := by
  rw [← LinearMap.mem_ker, F.horizontal_kernel]
  exact mem_comm _ _

theorem vertical_on_layer {x : L} (hx : x ∈ layer L 2) : F.vertical x = 0 :=
  F.second hx F.central (Nat.lt_succ_self _)

theorem vertical_mem : F.b F.central ∈ comm L := by
  rw [F.first]
  exact basis_mem_tail _ _ le_rfl

theorem vertical_self : F.vertical (F.b F.central) = 1 := by simp [vertical]

end Frame
end Chowla.Subdirect
