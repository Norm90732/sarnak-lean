module

public import Chowla.Transport.Rational
public import Chowla.Transport.Quotient

/-! # Homogeneous coordinates on one realified quotient -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.Transport

section

variable {V κ : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Basis κ ℝ V) (w : κ → ℕ)

abbrev Active (w : κ → ℕ) := {i : κ // w i = 1}

def extract : V →ₗ[ℝ] (Active w → ℝ) := LinearMap.pi (fun i => b.coord i.val)

lemma extract_apply (x : V) (i : Active w) :
    extract b w x i = b.repr x i.val := rfl

lemma extract_ker {x : V} (hx : x ∈ Submodule.span ℝ (b '' {i | 0 < w i})) :
    extract b w x = 0 ↔ x ∈ Submodule.span ℝ (b '' {i | 1 < w i}) := by
  classical
  rw [b.mem_span_image] at hx ⊢
  constructor
  · intro h i hi
    have hpos : 0 < w i := hx hi
    change 1 < w i
    by_contra! hn
    exact (Finsupp.mem_support_iff.mp hi) (congrFun h ⟨i, by omega⟩)
  · intro h
    funext i
    change b.repr x i.val = 0
    by_contra hi
    have hlt : 1 < w i.val := h (Finsupp.mem_support_iff.mpr hi)
    exact (ne_of_gt hlt) i.property

variable [Fintype κ]

def insertCoord : (Active w → ℝ) →ₗ[ℝ] V where
  toFun z := ∑ i, z i • b i.val
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, mul_smul]

lemma insertCoord_mem (z : Active w → ℝ) :
    insertCoord b w z ∈ Submodule.span ℝ (b '' {i | 0 < w i}) := by
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨i.val, show 0 < w i.val by rw [i.property]; decide, rfl⟩)

lemma extract_insertCoord (z : Active w → ℝ) : extract b w (insertCoord b w z) = z := by
  classical
  funext j
  change b.repr (∑ i, z i • b i.val) j.val = z j
  simp [map_sum, Finsupp.finsetSum_apply, Basis.repr_self,
    Finsupp.single_apply, Subtype.val_inj]

end

variable {L ι κ : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s t k : ℕ} {F : NilpotentLieFiltration L s} {A : Target F} {e : Basis ι ℚ L} {H : ℕ}

/-- Rational data from which we construct a bounded chart. -/
structure Frame (A : Target F) (t k : ℕ) (e : Basis ι ℚ L) (H : ℕ) (κ : Type*) where
  basis : Basis κ ℚ L
  weight : κ → ℕ
  height : ∀ i j, RationalHeightLE (e.repr (basis i) j) H
  upper : A.cut t (k+1) k = Submodule.span ℚ (basis '' {i | 0 < weight i})
  lower : A.cut t k k = Submodule.span ℚ (basis '' {i | 1 < weight i})

lemma frame_exists [Fintype ι] (A : Target F) (t k : ℕ)
    (hH : 1 ≤ H) (hF : ∀ j, Spanned e H (F.layer j))
    (hA : ∀ j, Spanned e H (A.space j)) :
    Nonempty (Frame A t k e H (Fin (finrank ℚ L))) := by
  obtain ⟨b, w, hb, hu, hv⟩ := Spanned.flag ((hA k).sup (hF (index t (k+1) k)))
    ((hA k).sup (hF (index t k k))) hH (A.down t k k)
  exact ⟨b, w, hb, hu, hv⟩

variable [Fintype κ] (B : Frame A t k e H κ)

def Frame.chart : QuotientChart A.real t k (Active B.weight) where
  read := (extract (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  write := (insertCoord (B.basis.baseChange ℝ) B.weight).restrictScalars ℚ
  ker x hx := by
    rw [A.real_cut, real_flag _ _ B.upper] at hx
    rw [A.real_cut, real_flag _ _ B.lower]
    exact extract_ker _ _ hx
  mem z := by
    rw [A.real_cut, real_flag _ _ B.upper]
    exact insertCoord_mem _ _ _
  split z := extract_insertCoord (B.basis.baseChange ℝ) B.weight z

lemma Frame.card [Fintype ι] : Fintype.card (Active B.weight) ≤ Fintype.card ι := by
  rw [← finrank_eq_card_basis e, finrank_eq_card_basis B.basis]
  exact Fintype.card_subtype_le _

end Chowla.Transport
