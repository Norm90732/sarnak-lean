module

public import Chowla.Lift.Walk

/-! # Exact and real edge relations on the last lift -/

@[expose] public section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d l : ℕ} {M ε R : ℝ} {φ ρ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {a : α → ℚ}

/-- A rational solution of all the edge equations. -/
def ExactEdges (E : Edges α) (V : Finset α) (a : α → ℚ) (d : ℕ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0

/-- The real error left after removing the rational solution. -/
def RealEdges (E : Edges α) (V : Finset α) (ρ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    |(q : ℝ)^d * ρ x - (p : ℝ)^d * ρ y| ≤ ε

theorem split_edges (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (ha : ∀ x ∈ V, ((a x).den : ℝ) ≤ R ∧ |φ x - (a x : ℝ)| ≤ 2 * l * R * ε)
    (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ExactEdges E V a d ∧ RealEdges E V (fun x => φ x - a x) d ε := by
  have both : ∀ ⦃x y : α⦄, x ∈ V → y ∈ V → ∀ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
      Near ((q : ℝ)^d * (a x : ℝ) - (p : ℝ)^d * (a y : ℝ)) 0 ∧
      |(q : ℝ)^d * (φ x - a x) - (p : ℝ)^d * (φ y - a y)| ≤ ε := by
    intro x y hx hy p q he
    have hx' := ha _ hx
    have hy' := ha _ hy
    have hR := (Nat.cast_nonneg _).trans hx'.1
    obtain ⟨hp',hq'⟩ := hE.labels he
    have hφ' := hφ he
    rw [← Nat.cast_pow, ← Nat.cast_pow] at hφ' ⊢
    apply Near.split (D := 2 * M * (2 * l * R * ε)) hφ'
    · rw [Nat.cast_pow, Nat.cast_pow, two_mul, add_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)^d),
        abs_of_nonneg (by positivity : 0 ≤ (p : ℝ)^d)]
      exact add_le_add (mul_le_mul (hp _ hq') hx'.2 (abs_nonneg _) hM)
        (mul_le_mul (hp _ hp') hy'.2 (abs_nonneg _) hM)
    · refine lt_of_le_of_lt ?_ hsmall
      rw [sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hx'.1 hy'.1 (by positivity) hR) (by positivity)
  exact ⟨fun _ _ hx hy _ _ he => (both hx hy he).1, fun _ _ hx hy _ _ he => (both hx hy he).2⟩

/-- At a sufficiently high lift, the closed walks give a rational solution on
every retained vertex and the real residual has the original sharp error. -/
theorem decompose [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (M^l)^2 ≤ R) (hsmall : R^2 * (ε + 2 * M * (2 * l * R * ε)) < 1) :
    ∃ (a : α → ℚ) (ρ : α → ℝ), (∀ x, φ x = (a x : ℝ) + ρ x) ∧
      (∀ x ∈ V, ((a x).den : ℝ) ≤ R) ∧ ExactEdges E V a d ∧ RealEdges E V ρ d ε := by
  have h : ∀ x, ∃ r : ℚ, x ∈ V → (r.den : ℝ) ≤ R ∧ |φ x - r| ≤ 2 * l * R * ε := by
    intro x
    by_cases hx : x ∈ V
    · obtain ⟨r,hr,hx'⟩ := rational_of_walks hE hφ hd hε hM hp hdeg hsize hx
      exact ⟨r,fun _ => ⟨hr.trans hR,hx'.trans (by gcongr)⟩⟩
    · exact ⟨0,fun h' => (hx h').elim⟩
  choose a ha using h
  exact ⟨a, fun x => φ x - a x, fun x => by ring, fun x hx => (ha x hx).1,
    split_edges hE hφ hε (zero_le_one.trans hM) hp ha hsmall⟩

theorem ExactEdges.transfer (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    (hq : q.Coprime (a x).den) : (a x).den ∣ (a y).den := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  exact Near.den_dvd hh (hq.pow_left _)

theorem ExactEdges.edge_congr (h : ExactEdges E V a d)
    {x y : α} (hx : x ∈ V) (hy : y ∈ V) {p q : ℕ} (he : (p,q) ∈ E x y)
    {b : ℕ} (ha : (a x).den = b) (hb : (a y).den = b) :
    ((a y).num : ZMod b) * (p : ZMod b)^d = (a x).num * (q : ZMod b)^d := by
  have hh := h hx hy he
  rw [← Nat.cast_pow, ← Nat.cast_pow] at hh
  simpa only [Nat.cast_pow] using Near.numerator_eq ha hb hh

end Chowla.Lift
