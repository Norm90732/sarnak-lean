module

public import Chowla.Forbidden.Dichotomy
public import Chowla.Horizontal.Approx
public import OAI.Combinatorics.Progressions.Polynomial.AdaptedBinomialFactorization

/-! # Forbidden labels for the polynomial orbits of the selected tests -/

@[expose] public section
noncomputable section
open Finset Module OAI.Erdos3
open scoped TensorProduct
namespace Chowla.Forbidden
open Direct Terminal Lift MarkedGraph
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d A : ℕ} {G : Geometry s d} {ι : Type*}

/-- Real interpolation of the original orbit evaluated by a horizontal form. -/
def orbit (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (t : ℝ) : ℝ :=
  Subdirect.realForm χ (G.model.filtration.realification.polynomialOrbitRealEval
    (fun _ : Unit => 1) (fun _ => t) T.orbit).coord

theorem orbit_nat (χ : G.L →ₗ[ℚ] ℚ) (T : Nil G) (n : ℕ) :
    orbit χ T n = Subdirect.realForm χ
      (G.model.filtration.realification.polynomialOrbitEval
        (fun _ : Unit => 1) (fun _ => (n:ℤ)) T.orbit).coord := by
  unfold orbit
  rw [← NilpotentLieFiltration.polynomialOrbitRealEval_integer]
  simp only [Int.cast_natCast]

theorem Approx.horizontal {χ : G.L →ₗ[ℚ] ℚ} {T : Nil G} {z h : ℕ} {K : ℝ}
    (a : Approx A (orbit χ T) z h K) :
    Horizontal.Approx χ T A z h K := by
  obtain ⟨D,m,hm,hk,ht⟩ := a.on_block
  exact ⟨D,m,hm,hk,fun n hn => by rw [← orbit_nat]; exact ht n hn⟩

variable [Fintype ι] {E : Edges ι} {z : ι → ℕ}
  {f : ι → ℕ → ℂ} {U : Finset ℕ} {X h : ℕ} {Q δ K : ℝ}

/-- Every bounded nonzero horizontal character is excluded from the
cofactor comparison on both sides of a retained edge. -/
def Safe (E : Edges ι) (z : ι → ℕ) (T : ι → Nil G) (A h : ℕ) (K Q : ℝ) : Prop :=
  ∀ ⦃i l p q⦄, (p,q) ∈ E i l → ∀ χ ∈ forms G.model.basis ⌊K⌋₊,
    ¬Cofactor A (orbit χ (T i)) (z i) h K Q q ∧
    ¬Cofactor A (orbit χ (T l)) (z l) h K Q p

theorem native (a : Graph E z f U X h Q δ) (hδ : 0 ≤ δ) (T : ι → Nil G)
    (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation A * (2*K)) < h)
    (hc : 32 * (labelBound d ⌊K⌋₊ : ℝ) ≤ δ * U.card) :
    (∃ χ ∈ forms G.model.basis ⌊K⌋₊, ∃ V : Finset ι,
      δ * height X h < 16 * (formBound d ⌊K⌋₊ : ℝ) * V.card ∧
      ∀ i ∈ V, Horizontal.Approx χ (T i) A (z i) h K) ∨
    (∃ E' : Edges ι, E' ≤ E ∧ Graph E' z f U X h Q (δ/2) ∧
      Safe E' z T A h K Q) := by
  rcases dichotomy a hδ G.model.basis (fun χ i => orbit χ (T i)) hK hr hc with
    ⟨χ,hχ,V,hv,hV⟩ | ⟨E',hs,hg,he⟩
  · exact .inl ⟨χ,hχ,V,hv,fun i hi => (hV i hi).horizontal⟩
  right
  refine ⟨E',hs,hg,?_⟩
  intro i l p q hm χ hχ
  exact ⟨(he hm χ hχ).2.2,(he (hg.balanced hm) χ hχ).2.2⟩

end Chowla.Forbidden
