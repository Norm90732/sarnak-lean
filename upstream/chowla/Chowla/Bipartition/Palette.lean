module

public import Chowla.Forbidden.Forms

/-! # Counting rational automorphisms and common denominators -/

@[expose] public section
noncomputable section
open Finset Module OAI.Erdos3 Chowla.Subdirect
open scoped Classical

namespace Chowla.Bipartition
open Forbidden

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {m : ℕ}

def maps (e : Basis (Fin m) ℚ L) (p : ℝ) : Set (L ≃ₗ⁅ℚ⁆ L) :=
  {φ | (∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)}

theorem count_maps (e : Basis (Fin m) ℚ L) (p : ℝ) :
    (maps e p).Finite ∧ (maps e p).ncard ≤ formBound (m*m) ⌊Real.exp p⌋₊ := by
  let T : Set (Fin m × Fin m → ℚ) := {c | ∀ x, rationalLogHeight (c x) ≤ p}
  obtain ⟨ht,hc⟩ := finite_card_bounded_height_arrays T ⌊Real.exp p⌋₊
    (fun _ h x => (Subdirect.height_floor_exp _ _).mpr (h x))
  let f (φ : L ≃ₗ⁅ℚ⁆ L) := fun x : Fin m × Fin m => e.repr (φ (e x.1)) x.2
  have hf : Function.Injective f := by
    intro φ ψ he
    have hl : φ.toLinearEquiv.toLinearMap = ψ.toLinearEquiv.toLinearMap := by
      apply e.ext
      intro i
      apply e.repr.injective
      ext j
      exact congrFun he (i,j)
    ext x
    exact DFunLike.congr_fun hl x
  have hm : Set.MapsTo f (maps e p) T := fun _ h x => h.1 x.1 x.2
  refine ⟨Set.Finite.of_injOn hm hf.injOn ht,?_⟩
  exact (Set.ncard_le_ncard_of_injOn f hm hf.injOn ht).trans
    (by simpa only [formBound,Fintype.card_prod,Fintype.card_fin] using hc)

/-- The palette also controls the inverse, which is needed when
returning a horizontal obstruction to the original vertex. -/
def palette (e : Basis (Fin m) ℚ L) (p : ℝ) : Finset ((L ≃ₗ⁅ℚ⁆ L) × ℕ) :=
  (count_maps e p).1.toFinset ×ˢ Ioc 0 ⌊Real.exp p⌋₊

theorem mem_palette {e : Basis (Fin m) ℚ L} {p : ℝ} {φ : L ≃ₗ⁅ℚ⁆ L} {b : ℕ} :
    (φ,b) ∈ palette e p ↔
      ((∀ i j, rationalLogHeight (e.repr (φ (e i)) j) ≤ p) ∧
       (∀ i j, rationalLogHeight (e.repr (φ.symm (e i)) j) ≤ p)) ∧
        0 < b ∧ (b:ℝ) ≤ Real.exp p := by
  rw [palette,mem_product,Set.Finite.mem_toFinset,mem_Ioc,
    Nat.le_floor_iff (Real.exp_pos _).le]
  rfl

/-- The factor 2 pays for the subsequent directed cut and its mirror. -/
theorem palette_cost (e : Basis (Fin m) ℚ L) {p T : ℝ}
    (hT : 6 ≤ T) (hp : Real.exp p ≤ T) :
    2*((palette e p).card:ℝ) ≤ T^(3*(m*m)+2) := by
  have hu : 2*(palette e p).card ≤ labelBound (m*m) ⌊Real.exp p⌋₊ := by
    rw [palette,card_product,← Set.ncard_eq_toFinset_card _ (count_maps e p).1,
      Nat.card_Ioc,Nat.sub_zero,labelBound]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (count_maps e p).2)
  have h₁ := labelBound_le (m := m*m) hT
    ((Nat.floor_le (Real.exp_pos _).le).trans hp)
  exact le_trans (by exact_mod_cast hu) h₁

theorem palette_exp (e : Basis (Fin m) ℚ L) {p : ℝ}
    (hp : 0 ≤ p) :
    2*((palette e p).card:ℝ) ≤ Real.exp (((3*(m*m)+2:ℕ):ℝ)*(p+5)) := by
  have hm : 6 ≤ Real.exp (p+5) := by linarith [Real.add_one_le_exp (p+5)]
  rw [Real.exp_nat_mul]
  exact palette_cost e hm (Real.exp_le_exp.mpr (by linarith))

end Chowla.Bipartition
