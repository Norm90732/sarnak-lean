module

public import Chowla.Ascent.Compression
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One simultaneous fit estimate at fixed bins -/

@[expose] public section
noncomputable section
open Finset Filter Chowla.Law Chowla.Entropy
open scoped Topology BigOperators
namespace Chowla.Ascent

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem risk_extra (t : ℕ) :
    (𝔼 c, risk u t (fun z => w.W z * Fixed.U b c z) a) =
      risk u t (fun z => w.W z * Fixed.A b z) a := by
  let p := fun _ : Fixed.Choice b => (Fintype.card (Fixed.Choice b):ℝ)⁻¹
  let F := fun c z => w.W z * Fixed.U b c z
  have he : (fun z => w.W z * Fixed.A b z) = Haar.mixture p F := by
    funext z
    simp only [Fixed.A, expect_eq_sum_div_card, card_univ, div_eq_inv_mul, p, F,
      Haar.mixture, ← mul_sum]
    ring
  rw [he, ← risk_mixture u t p F a (w.row_bdd b)]
  simp only [expect_eq_sum_div_card, card_univ, p, F, div_eq_inv_mul, ← mul_sum]

theorem tendsto_rows (t : ℕ) :
    Tendsto (fun f => 𝔼 c, err u t (pull (Fixed.d b c) f)
      (fun z => w.W z * Fixed.U b c z) a) (fits u : Filter Obs)
      (𝓝 (risk u t (fun z => w.W z * Fixed.A b z) a)) := by
  rw [← risk_extra u w b a t]
  simp only [expect_eq_sum_div_card]
  exact (tendsto_finsetSum _ (fun c _ => tendsto_err_pull u t (Fixed.d_pos b c)
    (w.row_bdd b c) a)).div_const _

/-- One dictionary at the new length. The bound includes the whole
public period. The right-hand risk tests the old code against the
average extra mark from this fixed tuple of bins. -/
theorem fixed_step (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D) (hD' : D = ⌊Fixed.X b⌋₊)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K B ρ θ R : ℝ} (hK : 0 ≤ K) (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B)
    (hR : Fixed.cap b ≤ R) :
    ∃ a' : Code (D*H),
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) + θ * D * (H * ρ / B) ∧
      √(risk u (D*t) (w.extend hs hc).W a') ≤
        K * √(risk u t (fun z => w.W z * Fixed.A b z) a) +
          2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
          √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * R / θ))) := by
  have hsize (c) : D*H ≤ Fixed.d b c * H := Nat.mul_le_mul_right _ (hDd c)
  have hwin (c) : (Fixed.d b c:ℝ)*H / (↑(D*H):ℝ) ≤ K := by
    rw [Nat.cast_mul, div_le_iff₀ (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk c) (Nat.cast_nonneg _)
  obtain ⟨a', hcost, herr⟩ := Packet.compression u w b a hs hc hwide
    (Nat.mul_pos hD ht) (Nat.mul_pos hD hH) hsize hwin hB hw hρ hθ ha
  refine ⟨a', by rwa [← hD'] at hcost, ?_⟩
  let β := ((2:ℝ)^Fintype.card ι)⁻¹
  let E (r : ℝ) := √(√(8 * (K * β * ρ * r / θ)))
  have hE : E (Fixed.cap b) ≤ E R := by
    refine Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR ?_) hθ.le) (by norm_num)))
    unfold β
    positivity
  have hright := ((((tendsto_rows u w b a t).const_mul (K^2)).sqrt).add_const
    (2*√β)).add_const (E R)
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK] at hright
  refine le_of_tendsto_of_tendsto (tendsto_err u (D*t) (w.extend hs hc).bdd a').sqrt hright ?_
  filter_upwards [eventually_unit u] with f hf
  exact (herr f hf).trans (add_le_add (add_le_add
    (Real.sqrt_le_sqrt (Packet.input_le u w b a hs hc ht hH hD hsize hDd hk hf)) le_rfl) hE)

end Chowla.Ascent
