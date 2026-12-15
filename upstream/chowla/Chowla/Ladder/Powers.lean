module

public import Chowla.Ladder.Ranges

/-! # Fixed exponents and uniform grid room at the last length -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

def required (b : ℝ) := 2 + 1000 / (b/6)^2

/-- Constants a,A,B are fixed before X. The k-th dyadic interval is
selected by k in (2aR,R/4] or k in (2AR,BR]. -/
structure Powers (b a A B : ℝ) : Prop where
  pos : 0 < a
  small : 2*a ≤ 1/4
  large : 1 ≤ A
  wide : 2*A ≤ B
  first : 4096 * required b + 1 ≤ Real.log (1/4) - Real.log (2*a)
  second : 4096 * required b + 1 ≤ Real.log B - Real.log (2*A)

variable {a A B b c X ξ : ℝ} {H k : ℕ}

theorem required_two (b : ℝ) : 2 ≤ required b :=
  le_add_of_nonneg_right (by positivity)

theorem required_error (hb : 0 < b) : 1000 ≤ required b * (b/6)^2 := by
  unfold required
  field_simp
  nlinarith

theorem choose_powers (b : ℝ) (hA : 1 ≤ A) : ∃ a B : ℝ, Powers b a A B := by
  let M := 4096*required b + 1
  have hm : 0 ≤ M := by unfold M; linarith [required_two b]
  have he := Real.one_le_exp_iff.mpr hm
  have hp := Real.exp_pos M
  have hpos : 0 < A := by linarith
  refine ⟨1/4/Real.exp M/2, 2*A*Real.exp M, by positivity,?_,hA,
    le_mul_of_one_le_right (by positivity) he,?_,?_⟩
  · field_simp
    linarith
  · rw [show 2 * (1/4/Real.exp M/2) = 1/4/Real.exp M by ring,
      Real.log_div (by norm_num) hp.ne',Real.log_exp]
    change M ≤ _
    linarith
  · rw [Real.log_mul (by positivity) hp.ne',Real.log_exp]
    change M ≤ _
    linarith

theorem bins_mass {u v r : ℝ} (hu : 1 ≤ u*r) (hr : 0 < r) (hu' : 0 < u)
    (hv : u ≤ v) (hg : 4096*required b+1 ≤ Real.log v - Real.log u) :
    (bins (u*r) (v*r)).Nonempty ∧
    required b ≤ (∑ k ∈ bins (u*r) (v*r), 1/(k:ℝ)) / 4096 := by
  have h₁ := mul_le_mul_of_nonneg_right hv hr.le
  have h₀ := hu'.trans_le hv
  have he : 4096*required b+1 ≤ Real.log (v*r) - Real.log (u*r) := by
    rw [Real.log_mul h₀.ne' hr.ne',Real.log_mul hu'.ne' hr.ne']
    linarith
  exact ⟨bins_nonempty hu h₁ (by linarith [required_two b]),
    by linarith [mass_bins hu h₁]⟩

theorem power_room (hθ : Theta) (ha : 0 < a) :
    ∀ᶠ r : ℝ in atTop, 1 ≤ 2*a*r ∧
      ∀ ξ : ℝ, 1/r ≤ ξ → ξ ≤ 1 →
      ∀ s : Finset ℕ, (∀ k ∈ s, 2*a*r < k) → Supply s ξ := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hθ.count
  have ht := (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop).const_mul_atTop ha
  have he := (Real.tendsto_exp_div_pow_atTop 1).comp ht
  have hh := Real.tendsto_exp_atTop.comp ht
  filter_upwards [eventually_gt_atTop (0:ℝ),ht.eventually_ge_atTop 1,
    hh.eventually_ge_atTop N,he.eventually_ge_atTop (16/a),
    eventually_ge_atTop (12800/a^2)] with r hr h₁ h₂ h₃ h₄
  change 1 ≤ a*r at h₁
  change N ≤ Real.exp (a*r) at h₂
  change 16/a ≤ Real.exp (a*r)/(a*r)^1 at h₃
  have h₅ : 16*r ≤ Real.exp (a*r) := by
    rw [pow_one,le_div_iff₀ (by positivity)] at h₃
    exact le_trans (le_of_eq (by field_simp)) h₃
  refine ⟨by linarith,?_⟩
  intro ξ hξ hu s hs
  have hx : 0 < ξ := lt_of_lt_of_le (by positivity) hξ
  have hv (k : ℕ) (hk : k ∈ s) : Real.exp (a*r) ≤ (2:ℝ)^k := by
    have hb := (log_bounds (show 2^k ≤ (2:ℕ)^k ∧ 2^k < (2:ℕ)^(k+1) from
      ⟨le_rfl,pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)⟩)).1
    push_cast at hb
    apply (Real.log_le_log_iff (Real.exp_pos _) (by positivity)).mp
    rw [Real.log_exp]
    linarith [hs k hk]
  constructor
  · intro k hk
    have hp : 2 < (k:ℝ) := by linarith [hs k hk]
    exact_mod_cast hp.le
  · intro k hk
    refine ⟨hx,hu,?_⟩
    calc
      _ = 1/r * (16*r) := by field_simp
      _ ≤ _ := mul_le_mul hξ (h₅.trans (hv k hk)) (by positivity) hx.le
  · intro k hk x hx
    exact hN _ (h₂.trans ((hv k hk).trans (by exact_mod_cast hx)))
  · intro k hk
    have hh : a*r ≤ k := by linarith [hs k hk]
    calc
      _ ≤ r*a^2 := (div_le_iff₀ (by positivity)).mp h₄
      _ = 1/r * (a*r)^2 := by field_simp
      _ ≤ _ := mul_le_mul hξ (pow_le_pow_left₀ (by positivity) hh _)
        (sq_nonneg _) hx.le

/-- The original shrinkage δ^10 remains at least 1/R. -/
theorem base_shrink {X c : ℝ} {H : ℕ} (hc : c ≤ 1)
    (h : Base X (height X)) (hh : H ≤ height X) (ht : 1 ≤ triple H)
    (h₁ : 0 < Real.log (Real.log (H:ℝ))) (h₂ : 0 < Real.log (H:ℝ)) (h₃ : 0 < H) :
    1 / R X ≤ threshold c H ^ 10 := by
  have hv : triple H ≤ R X := by
    have hb := final_z (c := 1) le_rfl hh h ht h₁ h₂ h₃
    rw [threshold_z 1 (by linarith),Real.rpow_one] at hb
    exact hb
  have hp : 0 < triple H := by linarith
  rw [threshold,Real.rpow_neg hp.le,inv_pow,← Real.rpow_mul_natCast hp.le,one_div]
  have ht' : (triple H) ^ (c/100 * (10:ℕ)) ≤ triple H := by
    simpa using Real.rpow_le_rpow_of_exponent_le ht
      (show c/100 * (10:ℕ) ≤ 1 by push_cast; linarith)
  exact inv_anti₀ (by positivity) (ht'.trans hv)

end Chowla.Ladder
