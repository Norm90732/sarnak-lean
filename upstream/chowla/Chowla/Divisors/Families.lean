module

public import Chowla.Divisors.Assemble
public import Chowla.Divisors.Caps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

open Real Filter

/-- Tagged families at all sufficiently large scales. The loss estimate holds
simultaneously in every ordinary cutoff law and at every integer prefix.
The center loss is stated separately in the original normalization. -/
theorem families (J : Finset ℚ) (D : ℕ)
    (hJ : ∀ s ∈ J, (↑⌊(D:ℚ)*s⌋:ℚ) = D*s) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ, 0 < γ → γ < c → ∀ η : ℝ, 0 < η →
    ∀ᶠ Q : ℕ in atTop, ∃ A : Finset ℕ,
      (∀ d ∈ A, Q ≤ d ∧ d < 2*Q) ∧ (∀ d ∈ A, D ∣ d) ∧
      0 < mass A ∧ log (1 / mass A) ≤ (log Q)^(1/5:ℝ) * log (log Q) ∧
      (∀ u b, losses u b A (fun d z =>
        (exp ((c-γ)*log (log Q)^2) ≤ w A z ∧ w A z ≤ exp ((c+γ)*log (log Q)^2)) ∧
          (∀ s ∈ J, exp ((c-γ)*log (log Q)^2) ≤ wPlus A D (z+⌊(d:ℚ)*s⌋)))
          ≤ η*b*Q*mass A) ∧
      (∀ u b, I u b (fun _ n => w A n / mass A -
        W A (exp ((c-γ)*log (log Q)^2)) (exp ((c+γ)*log (log Q)^2)) n) ≤ η*b) := by
  refine ⟨rate,rate_pos,?_⟩
  intro γ hγ hg η hη
  let δ : ℝ := η / (8+4*(J.card:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (8+4*(J.card:ℝ))*δ ≤ η := by
    unfold δ
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  have hll : Tendsto (fun Q : ℕ => log (log Q)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    hll.eventually (eventually_ready hD hγ hg hδ)] with Q hQ H
  let x := log (log Q)
  obtain ⟨S,hR,hlo,hhi⟩ := H.pools hQ rfl
  obtain ⟨hμ,hl⟩ := H.tilt hQ rfl hR hlo
  have hb := H.bounds hR hlo hhi
  have ht := H.tiny hQ rfl hR hhi
  let A := family Q D (order x) S
  have hc (u : Cut) (b : ℕ) := hb.choices u b hJ ht he
  refine ⟨A,hb.span,fun d hd => (hb.tagged d hd).full,hμ,hl,hc,?_⟩
  intro u b
  exact center_loss u b hb.qpos hb.span hμ
    ((center_le_joint u b A (bot x γ) (top x γ)
      (fun d z => ∀ s ∈ J, bot x γ ≤ wPlus A D (z+⌊(d:ℚ)*s⌋))).trans (hc u b))

end Chowla.Divisors
