module

public import Chowla.Subdirect.Lower

/-! # Detecting the one-sided center from a nonzero kernel -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Classical
open LieModule LieAlgebra

namespace Chowla.Subdirect

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}

/-- A subspace stable under bracketing and missing the full one-dimensional
    center must vanish. This induction starts at the last central layer
    and does not require a choice of a flag of ideals. -/
theorem zero_of_missing_center (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (P : L → Prop) (hsmul : ∀ c : ℚ, ∀ x, P x → P (c • x))
    (hbr : ∀ x y : L, P x → P ⁅y,x⁆)
    (h : ¬ ∀ z ∈ center ℚ L, P z) :
    ∀ x, P x → x = 0 := by
  suffices h₀ : ∀ x ∈ layer L 0, P x → x = 0 from
    fun x hx => h₀ x (LieSubmodule.mem_top _) hx
  refine Nat.decreasingInduction (motive := fun n _ => ∀ x ∈ layer L n, P x → x = 0)
    ?_ ?_ (Nat.zero_le s)
  · intro n _ ih x hx hp
    have hc : x ∈ center ℚ L := fun y => ih _ (bracket_mem y hx) (hbr x y hp)
    by_contra hne
    apply h
    intro z hz
    have hx' : (⟨x,hc⟩ : center ℚ L) ≠ 0 := fun he => hne (congrArg Subtype.val he)
    obtain ⟨c,he⟩ := exists_smul_eq_of_finrank_eq_one hd hx' ⟨z,hz⟩
    have he' : c • x = z := congrArg Subtype.val he
    exact he' ▸ hsmul c x hp
  · rw [hnil]
    exact fun x hx _ => (LieSubmodule.mem_bot x).mp hx

variable (K : LieSubalgebra ℚ (L × L))

/-- Projection of the given Lie subalgebra to the first factor. -/
def left : K →ₗ⁅ℚ⁆ L := (LieHom.fst ℚ L L).comp K.incl

/-- Projection to the second factor. -/
def right : K →ₗ⁅ℚ⁆ L := (LieHom.snd ℚ L L).comp K.incl

@[simp] theorem left_apply (u : K) : left K u = u.val.1 := rfl

@[simp] theorem right_apply (u : K) : right K u = u.val.2 := rfl

def LeftCenter : Prop := ∀ z ∈ center ℚ L, (z,0) ∈ K

def RightCenter : Prop := ∀ z ∈ center ℚ L, (0,z) ∈ K

theorem right_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hL : Function.Surjective (left K)) (h : ¬ LeftCenter K) :
    Function.Injective (right K) := by
  have h₀ : ∀ x, (x,0) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (x,0) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hL y
      simpa only [left_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.2 = b.val.2 := he
  refine Subtype.ext (Prod.ext (sub_eq_zero.mp (h₀ _ ?_)) he')
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

theorem left_injective (hnil : layer L s = ⊥)
    (hd : Module.finrank ℚ (center ℚ L) = 1)
    (hR : Function.Surjective (right K)) (h : ¬ RightCenter K) :
    Function.Injective (left K) := by
  have h₀ : ∀ x, (0,x) ∈ K → x = 0 := by
    refine zero_of_missing_center hnil hd (fun x => (0,x) ∈ K) ?_ ?_ h
    · intro c x hx
      simpa only [Prod.smul_mk, smul_zero] using K.smul_mem c hx
    · intro x y hx
      obtain ⟨u,rfl⟩ := hR y
      simpa only [right_apply, LieAlgebra.Prod.bracket_apply, lie_zero] using K.lie_mem u.property hx
  intro a b he
  have he' : a.val.1 = b.val.1 := he
  refine Subtype.ext (Prod.ext he' (sub_eq_zero.mp (h₀ _ ?_)))
  simpa only [Prod.mk_sub_mk, he', sub_self] using
    K.sub_mem (show (a.val.1,a.val.2) ∈ K from a.property)
      (show (b.val.1,b.val.2) ∈ K from b.property)

end Chowla.Subdirect
