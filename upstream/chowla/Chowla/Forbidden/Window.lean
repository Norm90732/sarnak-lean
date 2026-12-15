module

public import Chowla.Forbidden.Single

/-! # Cofactor windows and denominator clearing -/

@[expose] public section
noncomputable section
open Finset Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.Forbidden

variable {P : Finset ℕ} {Q R K c : ℝ} {d : ℕ} {F : ℝ → ℝ}

/-- The denominator is common to all coefficients on this window. Error
is measured after clearing it. -/
def Approx (d : ℕ) (F : ℝ → ℝ) (c R K : ℝ) : Prop :=
  ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
    ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D t| ≤ K

/-- The cofactor radius R/Q contains the full pullback of the original
interval under t ↦ p t, since each label p is at least Q. -/
def Cofactor (d : ℕ) (F : ℝ → ℝ) (c R K Q : ℝ) (p : ℕ) : Prop :=
  Approx d (fun t => F (p*t)) (c/p) (R/Q) K

lemma Approx.mono {K' : ℝ} (h : Approx d F c R K) (hle : K ≤ K') :
    Approx d F c R K' := by
  obtain ⟨D,m,hm,hk,h⟩ := h
  exact ⟨D,m,hm,hk.trans hle,fun t ht => (h t ht).trans hle⟩

lemma Approx.on_block {z h : ℕ} (a : Approx d F z h K) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ n ∈ Ico z (z+h), |(m:ℝ)*F n - rightEval d D n| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,fun n hn => hD _ ?_⟩
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h₁)),sub_le_iff_le_add',← Nat.cast_add]
  exact Nat.cast_le.mpr h₂.le

lemma Cofactor.pullback {p : ℕ} (hQ : 0 < Q) (hp : Q ≤ (p:ℝ))
    (a : Cofactor d F c R K Q p) :
    ∃ D : ℕ → ℤ, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ K ∧
      ∀ t : ℝ, |t-c| ≤ R → |(m:ℝ)*F t - rightEval d D (t/p)| ≤ K := by
  obtain ⟨D,m,hm,hk,hD⟩ := a
  refine ⟨D,m,hm,hk,?_⟩
  intro t ht
  have hp' := hQ.trans_le hp
  have hb : |t / p - c / p| ≤ R / Q := by
    rw [← sub_div,abs_div,abs_of_pos hp']
    exact (div_le_div_of_nonneg_right ht hp'.le).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans ht) hQ hp)
  simpa only [mul_div_cancel₀ _ hp'.ne'] using hD (t/p) hb

/-- Run the forbidden-label test for every form and every admissible
denominator. The denominator can depend on the prime being tested. -/
theorem cofactor_exclusion {ι : Type*} {f : ι → ℝ → ℝ}
    (hp : ∀ p ∈ P, Nat.Prime p)
    (hu : ∀ p ∈ P, Q ≤ (p:ℝ) ∧ (p:ℝ) ≤ 2*Q)
    (hQ : 1 ≤ Q) (hK : 0 ≤ K)
    (hr : (2*Q)^4 * max 1 (Poly.interpolation d * (2*K)) < R)
    (A : Finset ι) (hx : ∀ i ∈ A, ¬Approx d (f i) c R K) :
    ∃ bad : Finset ℕ, bad.card ≤ 2*(A.card * ⌊K⌋₊) ∧
      ∀ i ∈ A, ∀ p ∈ P, p ∉ bad → ¬Cofactor d (f i) c R K Q p := by
  let S := A ×ˢ Icc 1 ⌊K⌋₊
  let g (a : ι × ℕ) (t : ℝ) := (a.2:ℝ)*f a.1 t
  have he : ∀ a ∈ S, ∀ D : ℕ → ℤ,
      ¬∀ t : ℝ, |t-c| ≤ R → |g a t - rightEval d D t| ≤ K := by
    intro a ha D hD
    obtain ⟨hi,hm⟩ := mem_product.mp ha
    obtain ⟨hm',hk⟩ := mem_Icc.mp hm
    exact hx a.1 hi ⟨D,a.2,hm',(Nat.le_floor_iff hK).mp hk,hD⟩
  obtain ⟨B,hB,hb⟩ := finite_one hp (fun p hp' => (hu p hp').2) (by linarith) hr S he
  refine ⟨B,by simpa only [S,card_product,Nat.card_Icc, Nat.add_sub_cancel] using hB,?_⟩
  intro i hi p hp' hpb hc
  obtain ⟨D,m,hm,hk,hD⟩ := hc.pullback (zero_lt_one.trans_le hQ) (hu p hp').1
  have hs : (i,m) ∈ S :=
    mem_product.mpr ⟨hi,mem_Icc.mpr ⟨hm,(Nat.le_floor_iff hK).mpr hk⟩⟩
  exact hb (i,m) hs p hp' hpb D hD

end Chowla.Forbidden
