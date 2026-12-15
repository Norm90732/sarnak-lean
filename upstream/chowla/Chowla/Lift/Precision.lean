module

public import Chowla.Lift.Descend
public import Chowla.Lift.Scalar

/-! # Rescaling the top comparison to the scalar theorem -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

open Chowla.PrimeTwist

def height (k : ℕ) (h Q L : ℝ) := (h/Q)^k / (10*L)

variable {Y Q h L M δ : ℝ} {k : ℕ}

theorem height_ge (hk : 0 < k) (hQ : 0 < Q) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) :
    Q^(3*k) ≤ height k h Q L := by
  have hL0 := zero_lt_one.trans_le hL
  have h1 : 10*L ≤ (10*L)^k := by
    simpa only [pow_one] using pow_le_pow_right₀ (by linarith : 1 ≤ 10*L) (show 1 ≤ k from hk)
  have h2 : Q^3 * (10*L) ≤ h / Q := (le_div_iff₀ hQ).mpr
    ((le_of_eq (by ring : Q^3 * (10*L) * Q = Q^4 * (10*L))).trans hh)
  rw [height,le_div_iff₀ (by positivity),pow_mul]
  exact (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (Q^3)^k)).trans
    (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h2 _)

theorem precision_eq (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) = L * (Q/h)^k := by
  rw [height, div_pow,div_pow]
  field_simp

theorem precision_top (k : ℕ) (hQ : 0 < Q) (hh : 0 < h) (hL : 0 < L) :
    1 / (10 * height k h Q L) / Q^k = L / h^k := by
  rw [precision_eq _ hQ hh hL,div_pow]
  field_simp

/-- A single application of scalar synchronization with all losses denoted by M. -/
def Top (Y Q δ M : ℝ) (k : ℕ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α} {x φ : α → ℝ}
    {H : ℝ}, Positions E x P Y Q → Balanced E → Q^(3*k) ≤ H →
    δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
    Phase E φ k (1 / (10*H)) →
    Synchronized E univ x φ P k Y Q (1 / (10*H)) M M (1/M)

universe u

variable {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
  {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {P : Finset ℕ}

theorem Top.step (hs : Top.{u} Y Q δ M (k+1))
    (hp : Positions E x (dyadicPrimes Q) Y Q) (hsym : Balanced E)
    (hy : 12 ≤ Y) (hL : 1 ≤ L) (hh : Q^4 * (10*L) ≤ h) (hm : 1 ≤ M)
    (he : δ * (Fintype.card α:ℝ) * ((dyadicPrimes Q).card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : ∀ r, (f r).natDegree ≤ k+1) (hc : Compatible E x f (k+1) 1 Q h L) :
    ∃ S b g a T, Y * ((dyadicPrimes Q).card:ℝ)^2 / M ≤ countEdges E S S ∧
      Descends S E x f g a k b Y Q h L M T := by
  have hq := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hh' := (by positivity : 0 < Q^4 * (10*L)).trans_le hh
  have ht := top_phase (Nat.succ_pos k) hf hc
  rw [← precision_eq _ hq hh' hl] at ht
  obtain ⟨S,b,τ,hb,hb',_,hc',hτ,hS⟩ := hs hp hsym
    (height_ge (Nat.succ_pos k) hq hL hh) he ht
  rw [precision_top _ hq hh' hl] at hτ
  have hS' : ∀ r ∈ S, ∃ a : ℤ,
      |(f r).coeff (k+1) - ((a:ℝ)/b + τ/(x r)^(k+1))| ≤ M * (L/h^(k+1)) := by
    intro r hr
    rw [← precision_top _ hq hh' hl]
    exact hS r hr
  obtain ⟨g,a,T,hdesc⟩ := descend_of_scalar hp hy hh' hl hm hf hc hb hb' hτ hS'
  refine ⟨S,b,g,a,T,?_,hdesc⟩
  exact le_trans (le_of_eq (by ring)) hc'

end Poly
end
end Chowla.Lift
