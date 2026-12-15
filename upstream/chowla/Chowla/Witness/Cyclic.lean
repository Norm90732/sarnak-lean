module

public import Chowla.Witness.Iterate
public import Chowla.Join.CRT

/-! # The coprime step estimate on a cyclic group -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical NNRat
open OAI.Erdos3

namespace Chowla.Witness

open Chowla.Join

variable {L P p q : ℕ} [NeZero L] {S : Finset ℕ}

/-- A cyclic direction sampled using multiples in canonical representatives. -/
def grid (L : ℕ) [NeZero L] (p : ℕ) : Dir (ZMod L) :=
  ⟨multiples L p, multiples_nonempty L p⟩

theorem shifted_crt (hP : 0 < P) (hL : 4 * P ≤ L)
    (hp : P ≤ p) (hp' : p < 2 * P) (hq : P ≤ q) (hq' : q < 2 * P)
    (hpq : p.Coprime q) (F : ZMod L → ℝ) (hF : ∀ x, |F x| ≤ 1) (b d : ZMod L) :
    (𝔼 a ∈ multiples L p, 𝔼 c ∈ multiples L q, F (d - c - (b - a))) ≤
      (𝔼 t, F t) + 32 * (P : ℝ)^2 / L := by
  have h := crt_mean_sub hP hL hp hp' hq hq' hpq (fun t => (F (t + (d - b)) : ℂ))
    (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hF _)
  have hr := (Complex.re_le_norm _).trans h
  simp only [Complex.sub_re, re_avg, Complex.ofReal_re] at hr
  have hshift : (𝔼 t, F (t + (d - b))) = 𝔼 t, F t :=
    Fintype.expect_equiv (Equiv.addRight (d - b)) _ _ (fun _ => rfl)
  rw [hshift] at hr
  refine le_trans (le_of_eq ?_) ((sub_le_iff_le_add'.mp hr))
  apply Finset.expect_congr rfl
  intro a _
  apply Finset.expect_congr rfl
  intro c _
  congr 1
  abel

theorem coprime_mixing (hP : 0 < P) (hL : 4 * P ≤ L)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j) :
    Mixing S (grid L) (32 * (P : ℝ)^2 / L) := by
  intro i hi j hj hne F hF
  obtain ⟨hi₁, hi₂⟩ := hband i hi
  obtain ⟨hj₁, hj₂⟩ := hband j hj
  simp only [pairs, grid, Finset.expect_product, step]
  rw [Finset.expect_comm]
  apply Finset.expect_le (multiples_nonempty L i)
  intro b _
  rw [← avg_cycle (multiples L j) (multiples L i) (multiples L j)]
  exact Finset.expect_le (multiples_nonempty L j) fun d _ =>
    shifted_crt hP hL hi₁ hi₂ hj₁ hj₂ (hc i hi j hj hne) F hF b d

/-- Concatenate all the local cyclic directions. The resulting Gowers
    order is exactly 2^s − 1. -/
theorem cyclic_join (hP : 0 < P) (hL : 4 * P ≤ L) (hS : S.Nonempty)
    (hband : ∀ i ∈ S, P ≤ i ∧ i < 2 * P)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → i.Coprime j)
    {s : ℕ} (hs : 0 < s) {f : ZMod L → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    (𝔼 p ∈ S, box (List.replicate s (grid L p)) f) ^ (2 ^ depth s) ≤
      gowersNorm (2 ^ s - 1) f ^ (2 ^ (2 ^ s - 1)) +
        cost s * (32 * (P : ℝ)^2 / L + 1 / S.card) :=
  (coprime_mixing hP hL hband hc).concat (by positivity) hS hs hf

end Chowla.Witness
