module

public import Chowla.PrimeTwist.FrequentStatement
public import Chowla.PrimeTwist.Palette
public import Chowla.PrimeTwist.SupportedGeometry
public import Chowla.Lift.Normalization

/-!
# From normalized comparisons to many raw horizontal obstructions

Normalize once. Every remaining dense induced graph then has a local
obstruction with the very same clearing multiplier. Delete all vertices
carrying one of these obstructions, and count the possible integral forms.
-/

@[expose] public section
open Filter Finset Chowla.Lift Chowla.Lift.Poly ErdosGRH
namespace Chowla.PrimeTwist.Spectrum

universe u v

theorem eventually_frequent (hGRH : DirichletLNonvanishingRightOfHalf) (r d : ℕ)
    (hn : Normalization.{u,v} r d (sampleDegree (2*d) (d+3))) :
    Frequent.{u,v} r d := by
  obtain ⟨A,a,hA,ha,hn⟩ := hn
  obtain ⟨C,c,_,hc,hg⟩ :=
    eventually_supported_geometry.{v,u} hGRH r d (d+3) (by omega)
  let L := 4 + 2*C + (2*C+3)*r
  have hL : 0 < L := by unfold L; omega
  have hal : 0 < ((A*2 : ℕ):ℝ) := by positivity
  refine ⟨A*L,min a (c / ((A*2 : ℕ):ℝ)),Nat.mul_pos hA hL,
    lt_min ha (div_pos hc hal),?_⟩
  filter_upwards [hn,hg,eventually_scale hGRH] with Y hn hg hscale
  intro Q hQ₁ hQ₂ α ι _ _ _ _ B b₀ E x v z h T hr hp hb ht hT hh hh' hm hb₀ hb₁ hB he
  have hN : 1 ≤ ((dyadicPrimes Q).card:ℝ) := by linarith [(hscale Q hQ₁ hQ₂).n16]
  have hT' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_left _ _))
  obtain ⟨S,b,R,W,hb',hbk,hdiv,hsize,hW,hv,he'⟩ :=
    hn Q hQ₁ hQ₂ hr hp hb ht hT' hh hm hb₀ hb₁ he
  let K := T^A
  have ht₁ : 1 ≤ T := by linarith
  have htk : T ≤ K := le_self_pow₀ ht₁ hA.ne'
  have hk := ht.trans htk
  have hk₁ := ht₁.trans htk
  have hk₂ : K ≤ K^2 := le_self_pow₀ hk₁ (by norm_num)
  have hk' : K^2 ≤ ((dyadicPrimes Q).card:ℝ)^c := by
    have hT'' := hT.trans (Real.rpow_le_rpow_of_exponent_le hN (min_le_right _ _))
    have ht₂ := pow_le_pow_left₀ (zero_le_one.trans ht₁) hT'' (A*2)
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hN),div_mul_cancel₀ _ hal.ne',
      pow_mul] at ht₂
    exact ht₂
  let H := fun (i : α) (m : ι → ℤ) => ∃ D : ℕ → ℤ, ∀ s : ℝ, |s - h*x i| ≤ h →
    |(b:ℝ) * (∑ t, (m t:ℝ) * vectorEval d (v i) s t) - rightEval d D s| ≤ K^(2*C)
  have hs : ∀ U ⊆ S, Y * ((dyadicPrimes Q).card:ℝ)^2 ≤ K^2 * countEdges E U U →
      ∃ i ∈ U, ∃ m : ι → ℤ, m ≠ 0 ∧ (∀ t, |(m t:ℝ)| ≤ K^(2*C)) ∧ H i m := by
    intro U hU hu
    have hw := hg B x v (fun i => normalCenter B d b (v i) (z i) (R i)) b R W Q h T K (K^2)
      E U hr hQ₁ hQ₂ hh hh' (hk.trans hk₂) hk' hk₁ hk₂ hB (htk.trans hk₂) hW hp hb hu
      (fun i hi => hv i (hU hi)) (fun {_ _ _ _} hi hj h => he' (hU hi) (hU hj) h)
    simpa only [H,pow_mul] using hw
  obtain ⟨U,m,_,hu,hm₀,hmt,hmH⟩ :=
    common_of_supported hp.labelling hb hk hsize (2*C) H hs
  have hmass : K^(3+(2*C+3)*Fintype.card ι) ≤ T^(A*L) := by
    rw [hr,pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hheight : K^(2*C) ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact pow_le_pow_right₀ hk₁ (by unfold L; omega)
  have hcost : K ≤ T^(A*L) := by
    rw [pow_mul T A L]
    exact le_self_pow₀ hk₁ hL.ne'
  refine ⟨U,b,m,hu.trans (mul_le_mul_of_nonneg_right hmass (Nat.cast_nonneg _)),
    hb',hbk.trans hcost,hdiv,hm₀,fun t => (hmt t).trans hheight,?_⟩
  intro i hi
  obtain ⟨D,hD⟩ := hmH i hi
  exact ⟨D,fun s hs => (hD s hs).trans hheight⟩

end Chowla.PrimeTwist.Spectrum
