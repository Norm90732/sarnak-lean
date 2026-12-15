module

public import Chowla.Lift.Magnitude

/-! # Return from the terminal graph to the original lift scale -/

@[expose] public section

namespace Chowla.Lift

open Finset
noncomputable section

variable {α : Type*} {d l : ℕ} {X φ ψ ρ : α → ℝ} {E : Edges α}
  {P : Finset ℕ} {V S U : Finset α} {Y Q u μ D η A B C ε t R M τ : ℝ}

/-- A common small denominator and a common real phase on an induced subgraph.
The scale parameter ε is the upper bound on the original edge error. -/
def Synchronized (E : Edges α) (V : Finset α) (X φ : α → ℝ) (P : Finset ℕ)
    (d : ℕ) (Y Q ε B C μ : ℝ) : Prop :=
  ∃ (S : Finset α) (b : ℕ) (z : ℝ), 0 < b ∧ (b : ℝ) ≤ B ∧ S ⊆ V ∧
    μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S ∧
    |z| ≤ C * Y^(d+1) * (ε / Q^d) ∧
    ∀ x ∈ S, ∃ a : ℤ,
      |φ x - ((a : ℝ) / b + z / (X x)^d)| ≤ C * (ε / Q^d)

/-- An integer change of scale multiplies both the phase error and the real
coefficient by the same factor, and preserves the denominator. -/
theorem Synchronized.return_scale {m : ℕ}
    (h : Synchronized E V X φ P d Y Q ε B C μ)
    (hψ : ∀ x ∈ V, Near (m * φ x - ψ x) 0) :
    Synchronized E V X ψ P d Y Q (m * ε) B C μ := by
  obtain ⟨S,b,z,hb,hB,hS,hedge,hz,hφ⟩ := h
  refine ⟨S,b,m*z,hb,hB,hS,hedge,?_,?_⟩
  · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
    exact (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)).trans (le_of_eq (by ring))
  intro x hx
  obtain ⟨a,ha⟩ := hφ x hx
  obtain ⟨k,hk⟩ := Near.exact_iff.mp (hψ x (hS hx))
  refine ⟨m*a-k*b, ?_⟩
  have eq : ψ x - (((m*a-k*b : ℤ) : ℝ) / b + m*z/(X x)^d) =
      m * (φ x - (a / (b : ℝ) + z / (X x)^d)) := by
    push_cast
    rw [← hk, sub_div, mul_div_cancel_right₀ _ (by positivity : (b : ℝ) ≠ 0)]
    ring
  rw [eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]
  exact (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans (le_of_eq (by ring))

def errorCost (d : ℕ) (A μ : ℝ) : ℝ := (2 * cost d)^5 * (1 + gain d A μ)

theorem Positions.weight_error (h : Positions E X P Y Q)
    {x : α}
    (hu : |u| ≤ gain d A μ * Y * D)
    (he : |weight X ρ Y d x - u| ≤ radius d Y D u 5) :
    |ρ x - u*Y^d/(X x)^d| ≤ errorCost d A μ * D := by
  have hY := h.ypos
  have hx := h.xpos x
  have h1 : |u|/Y ≤ gain d A μ * D := (div_le_iff₀ hY).mpr
    (hu.trans (le_of_eq (by ring)))
  have h2 : Y / X x ≤ 1 := div_le_one_of_le₀ (h.scale x).1 hx.le
  have eq : ρ x - u * Y^d/(X x)^d = (Y / X x)^d * (weight X ρ Y d x - u) := by
    unfold weight
    rw [div_pow, div_pow]
    field_simp
  rw [eq, abs_mul, abs_of_pos (by positivity : 0 < (Y / X x)^d)]
  refine (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (by positivity) h2)).trans
    (he.trans ?_)
  unfold radius errorCost
  calc
    _ ≤ (2 * cost d)^5 * (D + gain d A μ * D) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h1 _) (by unfold cost; positivity)
    _ = _ := by ring

theorem Positions.synchronize (h : Positions E X P Y Q) (hd : 0 < d)
    {a : α → ℚ} {b : ℕ} (hb : 0 < b) (hbB : (b : ℝ) ≤ B) (hS : S ⊆ V)
    (hφ : ∀ x, φ x = (a x : ℝ) + ρ x)
    (hρ : RealEdges E V ρ d ε) (hε : 0 ≤ ε) (hlarge : 2 * width d ≤ Y)
    (hμ : 0 < μ) (hA : 0 ≤ A) (hη : η + A / Y ≤ μ/2)
    (hmix : SpatialMix E V X P Y Q (width d) η A)
    (hP : 0 < P.card)
    (hedges : μ * Y * (P.card : ℝ)^2 ≤ countEdges E S S)
    (hu : ∀ x ∈ S, (a x).den = b ∧
      |weight X ρ Y d x - u| ≤ radius d Y (ε/Q^d) u 5) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A μ) μ := by
  have hY := h.ypos
  have hQ := h.qpos
  have hbound := h.magnitude hρ hε hd hlarge hμ hA hη hmix hP hS hedges
    (fun x hx => (hu x hx).2)
  refine ⟨S,b,u*Y^d,hb,hbB,hS,hedges,?_,?_⟩
  · have hgain : gain d A μ ≤ errorCost d A μ := by
      have hg := gain_ge hA hμ d
      have hc : 1 ≤ (2 * cost d)^5 := one_le_pow₀ (by linarith [cost_pos d])
      exact (by linarith : gain d A μ ≤ 1 + gain d A μ).trans
        (le_mul_of_one_le_left (by linarith) hc)
    rw [abs_mul, abs_of_pos (pow_pos hY d), pow_succ]
    exact (mul_le_mul_of_nonneg_right hbound (by positivity)).trans
      ((le_of_eq (by ring : gain d A μ * Y * (ε/Q^d) * Y^d =
        gain d A μ * (Y^d * Y) * (ε/Q^d))).trans (by gcongr))
  intro x hx
  obtain ⟨hden,hx'⟩ := hu x hx
  refine ⟨(a x).num, ?_⟩
  rw [hφ, Rat.cast_def, hden, add_sub_add_left_eq_sub]
  exact h.weight_error hbound hx'

/-- Finitary last-scale theorem. Mixing is used twice, once on the cleaned maximal
denominator graph and once on the reversed reciprocal locations. -/
theorem Positions.high_lift [DecidableEq α] {η₁ η₂ A₁ A₂ : ℝ}
    (h : Positions E X P Y Q) (hd : 0 < d) (hP : 0 < P.card)
    (hphase : Phase E φ d ε) (hε : 0 ≤ ε)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hR : (((2*Q)^d)^l)^2 ≤ R)
    (hsmall : R^2 * (ε + 2 * (2*Q)^d * (2 * l * R * ε)) < 1)
    (ht : 0 < t) (hmin : ∀ x ∈ V, t * (P.card : ℝ)^2 ≤ (row E V x).card)
    (hreach : Reaches E V U τ) (hu : U ⊆ V) (hU : t * Y + 2 * τ ≤ U.card) (hτ : 0 < τ)
    (hfac : ∀ b : ℕ, 0 < b → (b : ℝ) ≤ R →
      2 * (b.primeFactors.card : ℝ) ≤ (t/4) * P.card)
    (htwist : TwistedMix E V P d R η₁ A₁) (hη₁ : η₁ ≤ t/4)
    (hb0 : 0 < B) (hb : (2*A₁/t)^2 ≤ B) (hbq : B < Q)
    (hlarge : 2 * width d ≤ Y) (hA : 0 ≤ A₂)
    (hη₂ : η₂ + A₂ / Y ≤ (t^2/B)/2)
    (hspace : SpatialMix E V X P Y Q (width d) η₂ A₂) :
    Synchronized E V X φ P d Y Q ε B (errorCost d A₂ (t^2/B)) (t^2/B) := by
  have hM : 1 ≤ (2*Q)^d := one_le_pow₀ (by linarith [h.hQ])
  have hp : ∀ p ∈ P, (p : ℝ)^d ≤ (2*Q)^d :=
    fun p h' => pow_le_pow_left₀ (Nat.cast_nonneg _) (h.band _ h').2 _
  obtain ⟨a,ρ,hφ,ha,he,hρ⟩ := decompose h.labelling hphase hd hε hM hp hdeg hsize hR hsmall
  have hU0 : (0:ℝ) < U.card := by linarith [mul_pos ht h.ypos]
  have hv : V.Nonempty := (card_pos.mp (by exact_mod_cast hU0 : 0 < U.card)).mono hu
  have hB := he.max_bound h.labelling hv hP ht hmin ha hfac htwist hη₁
  obtain ⟨u,b,S,hb1,hb2,hS,hc,hcount⟩ :=
    common_core h hρ hε he (fun x hx => (hB x hx).trans hb) hb0 hbq ht hτ hreach hu hU hmin
  exact h.synchronize hd hb1 hb2 hS hφ hρ hε hlarge (by positivity) hA hη₂ hspace hP
    hcount hc

end
end Chowla.Lift
