module

public import Chowla.Sieve.Harmonic
public import Chowla.Sieve.Sharpen
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Finite polynomial recurrence with a single cost bound -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve
open Chowla.Law

/-- Cost of the harmonic selection and the subsequent sharpening. Here
A is the denominator budget in an ordinary integer Weyl estimate. -/
def recurrenceCost (j D A : ℕ) : ℕ :=
  let B := 32*D*A
  let F := D * slots j B
  A + 512*D + B + 4*F + 8*F*B

/-- Visits at relative density 1/T in the dyadic prime band force
a rational approximation at the scale η/P^j. -/
def Recurs (j P T U : ℕ) : Prop :=
  ∀ α η : ℝ, 0 ≤ η → (U:ℝ)*η ≤ 1 → ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
    (∀ n ∈ S, Near η (α*(n:ℝ)^j)) →
      ∃ b : ℕ, 0 < b ∧ b ≤ U ∧ Near (U*η/(P:ℝ)^j) (b*α)

variable {j P T U D A : ℕ} {W : ℕ → ℝ}

theorem Accurate.recurs (h : Accurate j P U W) (hp : 0 < P)
    (hj : 0 < j) (hd : 0 < D) (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hw : MonomialBound j P D A)
    (hm : ∀ S ⊆ primes P, (primes P).card ≤ T*S.card →
      (P:ℝ) ≤ D * ∑ n ∈ S, W n) : Recurs j P T U := by
  intro α η hη hu S hs hcount hnear
  let B := 32*D*A
  have hc' : A + 512*D + B + 4*(D*slots j B) + 8*(D*slots j B)*B ≤ U := hc
  have hb : B ≤ U := by omega
  have hf : 4*(D*slots j B) ≤ U := by omega
  have hbη := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hη).trans hu
  have hdη : 512*(D:ℝ)*η ≤ 1 := (mul_le_mul_of_nonneg_right
    (show 512*(D:ℝ) ≤ U by exact_mod_cast (show 512*D ≤ U by omega)) hη).trans hu
  obtain ⟨b, hpos, hbound, a, hcoarse⟩ :=
    h.coarse hp hd (by omega) S hs (hm S hs hcount) hnear hdη hw
  have hclose (n : ℕ) (hn : n ∈ S) : Near (B*η) ((b*α-a)*(n:ℝ)^j) :=
    (hnear n hn).rescale hbound a
  have hsharp := h.sharpen hp hj hf (hf.trans hU) S hs (hm S hs hcount)
    hbη hclose hcoarse
  refine ⟨b, hpos, hbound.trans hb, a, (le_div_iff₀ (by positivity)).mpr ?_⟩
  refine hsharp.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (show 8*(D*slots j B)*B ≤ U by omega)) hη

theorem sieve_recurs {R : ℕ} (hj : 0 < j) (hr : 0 < R) (hd : 0 < D)
    (hp : threshold (j+1) R ≤ P) (hP : 200^4 ≤ P)
    (hU : U ≤ P) (hc : recurrenceCost j D A ≤ U)
    (hm : 8*T*loss (j+1) R ≤ (D:ℝ))
    (h : Accurate j P U (weight (j+1) R P))
    (hw : MonomialBound j P D A) : Recurs j P T U :=
  h.recurs (by omega) hj hd hU hc hw (sieve_mass hr hp (prime_count hP) hm)

end Chowla.Sieve
