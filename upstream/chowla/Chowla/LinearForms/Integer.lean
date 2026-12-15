module

public import Chowla.LinearForms.Approximation
public import OAI.Combinatorics.Progressions.Geometry.SupportedCubeEquivTransport
public import Mathlib.Data.ZMod.ValMinAbs

/-! # Transport from integral windows to prime fields

The centered representatives agree with every specified integer argument.
Pair sums lift on the two windows, so both interval norms retain their
intrinsic integer normalization.
-/

@[expose] public section
set_option autoImplicit false

open scoped BigOperators
open OAI.Erdos3

namespace Chowla.LinearForms

/-- The centered integer representative of a residue class. -/
def Centered (q : ℕ) (x : ℤ) : Prop := x * 2 ∈ Set.Ioc (-(q : ℤ)) q

/-- Conditions ensuring the centered representatives and the Gowers cubes
    on the window are the same before and after reduction modulo q. -/
structure Fits (q : ℕ) (Q : Finset ℤ) : Prop where
  centered : ∀ x ∈ Q, Centered q x
  reflects : ReflectsPairSums (Int.castAddHom (ZMod q)) (Q : Set ℤ)

variable {q : ℕ} {Q : Finset ℤ}

theorem centered_of_small {x : ℤ} (hx : 2 * |x| < (q : ℤ)) : Centered q x := by
  have h₁ := le_abs_self x
  have h₂ := neg_le_abs x
  exact ⟨by omega, by omega⟩

theorem fits_of_small (h : ∀ x ∈ Q, 4 * |x| < (q : ℤ)) : Fits q Q := by
  constructor
  · intro x hx
    apply centered_of_small
    have := h x hx
    omega
  · intro a ha b hb c hc d hd he
    have heq : ((a + b : ℤ) : ZMod q) = ((c + d : ℤ) : ZMod q) := by
      rw [Int.cast_add, Int.cast_add]
      exact he
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp heq
    have hbnd (x : ℤ) (hx : x ∈ Q) : - (q : ℤ) < 4 * x ∧ 4 * x < (q : ℤ) := by
      have := h x hx
      have := le_abs_self x
      have := neg_le_abs x
      omega
    have := hbnd a ha
    have := hbnd b hb
    have := hbnd c hc
    have := hbnd d hd
    have he₀ := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
    omega

variable [NeZero q]

theorem Centered.val {x : ℤ} (h : Centered q x) : (x : ZMod q).valMinAbs = x :=
  (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, h⟩

namespace Fits

theorem lift_value (h : Fits q Q) {x : ℤ} (hx : x ∈ Q) :
    (Int.castAddHom (ZMod q) x).valMinAbs = x :=
  (h.centered x hx).val

theorem mem_lift (h : Fits q Q) {u : ZMod q} (hu : u ∈ Q.image (Int.castAddHom (ZMod q))) :
    u.valMinAbs ∈ Q := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
  rw [h.lift_value hx]
  exact hx

theorem restrict_lift (h : Fits q Q) (f : ℤ → ℂ) :
    restrictTo (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      imageExtension (Int.castAddHom (ZMod q)) Q f := by
  funext u
  by_cases hu : u ∈ Q.image (Int.castAddHom (ZMod q))
  · rw [restrictTo, ite_eq_left hu]
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    rw [h.lift_value hx, imageExtension_apply h.reflects.injOn f hx]
  · rw [restrictTo, ite_eq_right hu]
    exact (imageExtension_eq_zero f (by
      rintro ⟨x, hx, rfl⟩
      exact hu (Finset.mem_image.mpr ⟨x, hx, rfl⟩))).symm

theorem norm_lift (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    restrictedGowersNorm s (Q.image (Int.castAddHom (ZMod q))) (fun u => f u.valMinAbs) =
      finiteSupportGowersNorm s Q f := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  rw [finiteSupportGowersNorm_eq_restricted h.reflects]
  unfold restrictedGowersNorm
  rw [h.restrict_lift f, restrictTo_imageExtension]

theorem gowersNorm_le (h : Fits q Q) {s : ℕ} (hs : 0 < s) (f : ℤ → ℂ) :
    gowersNorm s (imageExtension (Int.castAddHom (ZMod q)) Q f) ≤
      finiteSupportGowersNorm s Q f := by
  rw [← h.restrict_lift, ← h.norm_lift hs]
  exact gowersNorm_le_restricted hs _ _

theorem phase_lift (h : Fits q Q) {θ : ℤ → ℂ} (hθ : IsFreimanPhase Q θ) :
    IsFreimanPhase (Q.image (Int.castAddHom (ZMod q))) (fun u => θ u.valMinAbs) := by
  refine ⟨fun _ hu => hθ.unit _ (h.mem_lift hu), ?_⟩
  intro t x y hx hxt hy hyt
  have he : x.valMinAbs + (y + t).valMinAbs = y.valMinAbs + (x + t).valMinAbs := by
    apply h.reflects _ (h.mem_lift hx) _ (h.mem_lift hyt) _ (h.mem_lift hy) _ (h.mem_lift hxt)
    simp only [Int.coe_castAddHom, ZMod.coe_valMinAbs]
    abel
  let d := (x + t).valMinAbs - x.valMinAbs
  have hdx : x.valMinAbs + d = (x + t).valMinAbs := by unfold d; omega
  have hdy : y.valMinAbs + d = (y + t).valMinAbs := by unfold d; omega
  have hi := hθ.parallel d x.valMinAbs y.valMinAbs (h.mem_lift hx)
    (hdx.symm ▸ h.mem_lift hxt) (h.mem_lift hy) (hdy.symm ▸ h.mem_lift hyt)
  simpa only [hdx, hdy] using hi

end Fits

end Chowla.LinearForms
