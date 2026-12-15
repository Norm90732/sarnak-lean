module

public import Chowla.Paths.Prepare

/-! # Polynomial dependence on the input density

For a cutoff σ ≥ A dᵏ the graph gives a path lower bound of order
d^(24 + 8k), and the common error budget may be taken of order
d^(48 + 16k). Constants here are independent of d, σ and the graph.
-/

@[expose] public section
noncomputable section
namespace Chowla.Paths

/-- The density and lower bound on the two test-set masses. -/
structure Range (A : ℝ) (k : ℕ) (d σ : ℝ) : Prop where
  dpos : 0 < d
  dle : d ≤ 1
  sig : A * d ^ k ≤ σ

/-- A uniform lower bound, indexed by its exponent in d. -/
def PowerBound (A : ℝ) (k n : ℕ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d σ, Range A k d σ → a * d ^ n ≤ f d σ

namespace PowerBound

variable {A : ℝ} {k m n : ℕ} {f g : ℝ → ℝ → ℝ}

theorem nonneg (h : PowerBound A k n f) {d σ : ℝ} (hR : Range A k d σ) :
    0 ≤ f d σ := by
  obtain ⟨a,ha,h⟩ := h
  exact (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)).trans (h _ _ hR)

theorem base (A : ℝ) (k : ℕ) : PowerBound A k 1 (fun d _ => d) :=
  ⟨1, zero_lt_one, fun d _ _ => by simp⟩

theorem sigma (hA : 0 < A) (k : ℕ) : PowerBound A k k (fun _ σ => σ) :=
  ⟨A,hA,fun _ _ hR => hR.sig⟩

theorem weaken {m : ℕ} (h : PowerBound A k n f) (hn : n ≤ m) :
    PowerBound A k m f := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  intro d σ hR
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hR.dpos.le hR.dle hn) ha.le).trans
    (h d σ hR)

theorem mul (hf : PowerBound A k m f) (hg : PowerBound A k n g) :
    PowerBound A k (m + n) (fun d σ => f d σ * g d σ) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨a*b,mul_pos ha hb,?_⟩
  intro d σ hR
  rw [pow_add, mul_mul_mul_comm]
  exact mul_le_mul (h₁ d σ hR) (h₂ d σ hR) (mul_nonneg hb.le (pow_nonneg hR.dpos.le n))
    ((mul_nonneg ha.le (pow_nonneg hR.dpos.le m)).trans (h₁ d σ hR))

theorem pow (hf : PowerBound A k m f) (n : ℕ) :
    PowerBound A k (m * n) (fun d σ => f d σ ^ n) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a ^ n,pow_pos ha n,?_⟩
  intro d σ hR
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ha.le (pow_nonneg hR.dpos.le _)) (h d σ hR) _

theorem div (hf : PowerBound A k m f) {b : ℝ} (hb : 0 < b) :
    PowerBound A k m (fun d σ => f d σ / b) := by
  obtain ⟨a,ha,h⟩ := hf
  refine ⟨a / b,div_pos ha hb,?_⟩
  intro d σ hR
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h d σ hR) hb.le

theorem min (hf : PowerBound A k n f) (hg : PowerBound A k n g) :
    PowerBound A k n (fun d σ => Min.min (f d σ) (g d σ)) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  refine ⟨Min.min a b,lt_min ha hb,?_⟩
  intro d σ hR
  have hp := pow_nonneg hR.dpos.le n
  exact le_min ((mul_le_mul_of_nonneg_right (min_le_left a b) hp).trans (h₁ d σ hR))
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hp).trans (h₂ d σ hR))

theorem cast (hf : PowerBound A k m f) (he : m = n) : PowerBound A k n f := he ▸ hf

end PowerBound

variable {A C : ℝ} {k : ℕ}

theorem bound_kappa (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 6 (fun d _ => kappa C d) :=
  ((((PowerBound.base A k).pow 3).div hc).pow 2).div
    (show 0 < 8 * (2 + 4 * C) ^ 2 by positivity)

theorem bound_side (A : ℝ) (k : ℕ) (hc : 0 < C) :
    PowerBound A k 7 (fun d _ => side C d) :=
  ((PowerBound.base A k).mul (bound_kappa A k hc)).div (show (0:ℝ) < 100 by norm_num)

def reachScale (C d σ : ℝ) := kappa C d * pairThreshold (kappa C d) σ * σ ^ 2

theorem bound_reach (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (12 + 4*k) (reachScale C) := by
  have hk := bound_kappa A k hc
  have hs := (PowerBound.sigma hA k).pow 2
  exact ((hk.mul ((hk.mul hs).div (show (0:ℝ) < 100 by norm_num))).mul hs).cast (by ring)

theorem bound_beta (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (beta C) :=
  ((((bound_reach hA k hc).div (show (0:ℝ) < 8 by norm_num)).pow 2).div
    (show (0:ℝ) < 2 by norm_num)).cast (by ring)

theorem bound_floorDeg (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (floorDeg C) :=
  ((bound_side A k hc).weaken (show 7 ≤ 24 + 8*k by omega)).min
    ((bound_beta hA k hc).div (show (0:ℝ) < 1000 by norm_num))

theorem bound_width (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (24 + 8*k) (width C) :=
  (bound_floorDeg hA k hc).div (show 0 < 8 * C by positivity)

/-- A simultaneous lower bound for every density-dependent budget. -/
def capacity (C d σ : ℝ) :=
  min (d ^ 2)
    (min (reachScale C d σ / (64*C))
      (min (width C d σ)
        (min (floorDeg C d σ / 8) (floorDeg C d σ * width C d σ / 8))))

theorem bound_capacity (hA : 0 < A) (k : ℕ) (hc : 0 < C) :
    PowerBound A k (48 + 16*k) (capacity C) := by
  have hf := bound_floorDeg hA k hc
  have hw := bound_width hA k hc
  have h₈ : (0:ℝ) < 8 := by norm_num
  have hd := ((PowerBound.base A k).pow 2).weaken (show 1 * 2 ≤ 48 + 16*k by omega)
  have hr := ((bound_reach hA k hc).div (show 0 < 64*C by positivity)).weaken
    (show 12 + 4*k ≤ 48 + 16*k by omega)
  have hn : 24 + 8*k ≤ 48 + 16*k := by omega
  have he := (((hf.mul hw).div h₈).cast
    (show (24 + 8*k) + (24 + 8*k) = 48 + 16*k by ring))
  exact hd.min (hr.min ((hw.weaken hn).min (((hf.div h₈).weaken hn).min he)))

end Chowla.Paths
