module

public import Chowla.Transport.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # Transport through one graded quotient

The test budget, global denominator and list size are independent of
the prime, the residue and the local factors. All affine and section
bounds are local to this single quotient. -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Transport
open Chowla.Law Chowla.Sieve

variable {G ι : Type*} [Group G] [Fintype ι]
  {L : Action G} {B U V : Subgroup G} {loc loc' out : Bound G}
  {P T W J D l : ℕ} {H E Q K : ℝ} {d : ι → ℕ}

theorem Layer.step (A : Layer U V ι) (hb : B ≤ V)
    (hd : ∀ i, d i ≤ J) (hl : 0 < l) (hk : 0 ≤ K) (he : 0 ≤ E)
    (hrec : ∀ j : ℕ, 0 < j → j ≤ J → Recurs j P T W)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hw : W < P) (hs : ((2:ℝ)^J+1)*W*Q < H)
    (hq : (↑(D*l^(J+1):ℕ):ℝ)*expanded J (Fintype.card ι) K E ≤ Q)
    (hU : ∀ p ∈ primes P, ∀ b : Fin p, ∀ g ∈ U, L p b g ∈ U)
    (hact : ∀ p ∈ primes P, ∀ b : Fin p, ∃ f : (ι → ℝ) →ₗ[ℝ] (ι → ℝ),
      Triangle d p l K f ∧ ∀ g ∈ U, A.proj (L p b g) = f (A.proj g))
    (hproj : ∀ a ∈ U, ∀ r ∈ U, loc a r → Smooth d H E (A.proj a) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ D ∧ OnGrid q (A.proj r))
    (hlift : ∀ x y : ι → ℝ, Smooth d (P*H) (expanded J (Fintype.card ι) K E) x →
      ∀ q : ℕ, 0 < q → q ≤ D*l^(J+1) → OnGrid q y → out (A.lift x) (A.lift y))
    (hres : ∀ p ∈ primes P, ∀ b : Fin p, ∀ a r x y : G, loc a r → out x y →
      loc' ((L p b x)⁻¹ * a) (r * (L p b y)⁻¹)) :
    Step L B U V loc loc' out P T (Fintype.card ι * (D*l^(J+1)))
      (choicesCost (Fintype.card ι) (D*l^(J+1)) (expanded J (Fintype.card ι) K E)) := by
  classical
  intro g hg
  let M := D * l^(J+1)
  let E' := expanded J (Fintype.card ι) K E
  have hsmall : W*Q ≤ H := by
    have hwq := mul_nonneg (Nat.cast_nonneg (α := ℝ) W) hQ
    linarith only [hs, mul_nonneg (show 0 ≤ (2:ℝ)^J by positivity) hwq]
  obtain ⟨F, hF, hfc, htests⟩ := tests_outside (M := M) (A.proj g) hd hrec hH hQ hsmall
  let S := ((choices M E' (A.proj g)).image (A.candidates g)).filter fun z => out z.1 z.2
  refine ⟨F, hF, hfc, S, (card_filter_le _ _).trans (card_image_le.trans
    (card_choices M E' (A.proj g))), ?_, ?_⟩
  · intro z hz
    obtain ⟨hz,hout⟩ := mem_filter.mp hz
    obtain ⟨r,_,rfl⟩ := mem_image.mp hz
    exact ⟨hout, A.candidate_mem hg r⟩
  intro p hp hgood b a ha r hr hloc hrem
  obtain ⟨f, hf, hf'⟩ := hact p hp b
  have hxy : f (A.proj g) = A.proj a + A.proj r :=
    (hf' g hg).symm.trans ((A.rem_iff ha (hU p hp b g hg) hr).mp (hb hrem))
  obtain ⟨has, q, hpos, hqd, hgrid⟩ := hproj a ha r hr hloc
  obtain ⟨y, hy, hx, hfx, hfy⟩ := hf.pullback hd hl hk he hpos hqd hp hH hw hs hq
    (htests p hp hgood) hxy has hgrid
  have hpos' := Nat.mul_pos hpos (pow_pos hl (J+1))
  have hbound : q*l^(J+1) ≤ M := Nat.mul_le_mul_right _ hqd
  have hout := hlift _ _ hx _ hpos' hbound hy
  have hPH : (1:ℝ) ≤ P*H := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast (show 1 ≤ P by omega)) hH
  have hmem : y ∈ choices M E' (A.proj g) := mem_choices hpos' hbound hy (hx.abs hPH)
  have hb' := A.residue (hU p hp b) hf' ha hr hfx hfy
  exact ⟨A.candidates g y, mem_filter.mpr ⟨mem_image_of_mem _ hmem, hout⟩,
    hb'.1, hb'.2, hres p hp b a r _ _ hloc hout⟩

end Chowla.Transport
