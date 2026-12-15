module

public import Chowla.PeriodicTwists.Characters
public import Chowla.PeriodicTwists.Marks
public import Chowla.PeriodicTwists.Periods
import Mathlib.Tactic.Positivity

/-! # Uniform periodic twists from the character estimate

Divide each residue class by its greatest common divisor with its
period. Orthogonality gives the same bound on each class. The only
loss is the sum over possible moduli and residues. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {S T : Finset ℕ} {j : ℕ}
  {X Q K E τ : ℝ}

theorem single_class_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ K) (a : ℕ) :
    ∑ i ∈ A, ‖residueSum (B i) q a (wave S T j τ)‖ ≤ X*E := by
  obtain ⟨g,m,r,hg,hgq,hm,hmq,hr,he,ha⟩ := reduced_class hq a
  have hg' : (g:ℝ) ≤ K := (Nat.cast_le.mpr hgq).trans hq'
  have hm' : (m:ℝ) ≤ K := (Nat.cast_le.mpr hmq).trans hq'
  have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hcnt : (A.card:ℝ)*Q^5 ≤ X/g :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hg' (by positivity)).trans hsize)
  have hx : 0 ≤ X := (mul_nonneg (by positivity) (hp.le.trans hg')).trans hsize
  let : NeZero m := ⟨hm.ne'⟩
  simp only [he,ha,residue_wave_norm hS hT hg hg']
  refine (residue_norm_sum_le (R := X/g*E) hr ?_).trans ?_
  · intro χ
    have h := hχ g hg hg' A _ (scaled_windows hg hW) hcnt m hm' χ
    simpa only [wave, mul_right_comm (tagged S T j _) _ (χ _)] using h
  · exact mul_le_mul_of_nonneg_right (div_le_self hx (by exact_mod_cast hg)) hE

/-- The periodic multiplier may be selected separately on each window.
In particular this covers all choices of subintervals and periods made
after inspecting a given family of exponential sums. -/
theorem periodic_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * ψ i n * (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤
      X*E*K^2 := by
  have hk := zero_le_one.trans hK
  have hx : 0 ≤ X := (show 0 ≤ (A.card:ℝ) * Q^5 * K by positivity).trans hsize
  have h := aggregate_periods hk (mul_nonneg hx hE)
    (single_class_bound hS hT hQ hE hW hsize hχ) q ψ hq hψ hb
  simpa only [wave,mul_right_comm (tagged S T j _) _ (ψ _ _)] using h

end Chowla.PeriodicTwists
