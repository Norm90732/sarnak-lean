module

public import Chowla.Extract.Bound
public import Chowla.Sieve.PrimeCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The two dyadic prime intervals at the first scale

All estimates concern individual finite words. Fixing a lower bound for
the mean of the short cubes determines the diagonal cutoff first. The
sieve precision can then be chosen independently of the prime scale. -/

@[expose] public section
noncomputable section
open Filter Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve

variable {N P J H R s K : ℕ} {B : ℤ → ℂ} {A δ : ℝ}

/-- The least number of positions per residue needed to cover the word. -/
def padded (N J : ℕ) : ℕ := (N + J - 1) / J

theorem padded_cover (N : ℕ) (hJ : 0 < J) :
    N ≤ J * padded N J ∧ J * padded N J < N + J := by
  have hd := Nat.mod_add_div (N + J - 1) J
  have hm := Nat.mod_lt (N + J - 1) hJ
  unfold padded
  omega

theorem padded_band (hJ : 0 < J) (hN : 2*J ≤ N) (j : ℕ) (hj : j ∈ primes J) :
    0 < j ∧ N ≤ j * padded N J ∧ j * padded N J ≤ 3*N := by
  obtain ⟨⟨hl,hu⟩, hprime⟩ := mem_primes.mp hj
  obtain ⟨hx,hy⟩ := padded_cover N hJ
  refine ⟨hprime.pos, hx.trans (Nat.mul_le_mul_right _ hl), ?_⟩
  have hw := Nat.mul_le_mul_right (padded N J) hu.le
  rw [mul_assoc] at hw
  omega

theorem padded_size (hJ : 0 < J) (hP : 0 < P) (hH : 2*K*J ≤ H)
    (hA : (H:ℝ) ≤ A * J) :
    2*P*K ≤ padded (P*H) J ∧
    (padded (P*H) J : ℝ) ≤ (A+1) * P := by
  obtain ⟨hx,hy⟩ := padded_cover (P*H) hJ
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hJ
    calc
      J * (2 * P * K) = P * (2*K*J) := by ring
      _ ≤ P*H := Nat.mul_le_mul_left _ hH
      _ ≤ _ := hx
  · have hu : (J:ℝ) * padded (P*H) J ≤ (P:ℝ)*H + J := by exact_mod_cast hy.le
    have hp : (1:ℝ) ≤ P := by exact_mod_cast hP
    apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hJ : (0:ℝ) < J)).mp
    refine hu.trans ?_
    linarith only [mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α := ℝ) P),
      mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α := ℝ) J)]

theorem displacement (K : ℕ) (p : ℕ) (hp : p ∈ primes P)
    (j : ℕ) (hj : j ∈ primes J) : p*j*K ≤ 4*P*J*K := by
  have hp' := (mem_primes.mp hp).1.2.le
  have hj' := (mem_primes.mp hj).1.2.le
  exact Nat.mul_le_mul_right K ((Nat.mul_le_mul hp' hj').trans_eq (by ring))

theorem band_nonempty (hJ : 200^4 ≤ J) : (primes J).Nonempty := by
  by_contra h
  have hc := prime_count hJ
  rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, mul_zero] at hc
  exact (Nat.cast_pos.mpr (by omega : 0 < J) : (0:ℝ) < J).not_ge hc

/-- Explicit loss in the row moment for a given choice of sieve truncation. -/
def gain (s R : ℕ) (A δ : ℝ) : ℝ :=
  (δ^2 / (2 * patternCost (A+1)) / loss (2^s) R) ^ (2^(2^s))

theorem gain_pos (s : ℕ) (hR : 0 < R) (hA : 0 ≤ A) (hδ : 0 < δ) :
    0 < gain s R A δ := by
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have hl := loss_pos (2^s) hR
  unfold gain
  positivity

theorem band_rows_lower (hs : 0 < s) (hK : 0 < K)
    (hR : 0 < R) (hP : threshold (2^s) R ≤ P) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hH : 2*K*J ≤ H) (ha : 0 ≤ A) (hA : (H:ℝ) ≤ A * J)
    (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1) (hδ : 0 < δ)
    (herr : ∀ {q : ℕ} [NeZero q], P ≤ q →
      loss (2^s) R * gowersNorm (2^s) (fluctuation (2^s) R P 0 q (N := q)) ≤
        δ^2 / (2 * patternCost (A+1)))
    (hdiag : ((diagonals s K).card : ℝ) / Nat.card (Reverse.Cube s K) < δ)
    (hlarge : 2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B) :
    gain s R A δ < rows (2^s) (padded (P*H) J) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH' : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hN : 2*J ≤ P*H := by
    have h := Nat.mul_le_mul_right J (show 2 ≤ 2*K by omega)
    exact (h.trans hH).trans (Nat.le_mul_of_pos_left _ hp')
  obtain ⟨hlo,hhi⟩ := padded_size hj' hp' hH hA
  have hS (p : ℕ) (h : p ∈ primes P) : p.Prime ∧ P ≤ p ∧ p < 2*P :=
    ⟨(mem_primes.mp h).2, (mem_primes.mp h).1⟩
  refine rows_lower hs hK (Nat.mul_pos hp' hH') hR hP hS (prime_count hp) hlo
    (by positivity) hhi (band_nonempty hj) (padded_band hj' hN) (displacement K)
    hsup hB hδ herr ?_
  exact lt_of_lt_of_le (by linarith only [hdiag]) hlarge

/-- At each fixed order and energy threshold, first choose a short window
K, then a bound for H/J. The lower bound is uniform in all subsequent
choices of P,H,J and of the original word. -/
theorem prime_rows_lower (hs : 0 < s) (hδ : 0 < δ) :
    ∀ᶠ K : ℕ in atTop, ∀ A : ℝ, 0 ≤ A → ∃ c : ℝ, 0 < c ∧
      ∀ᶠ P : ℕ in atTop, ∀ {H J : ℕ} {B : ℤ → ℂ},
        200^4 ≤ J → 2*K*J ≤ H → (H:ℝ) ≤ A * J →
        Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
        2*δ ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B →
        c < rows (2^s) (padded (P*H) J) (primes J) B := by
  filter_upwards [eventually_gt_atTop (0:ℕ), eventually_diagonals_lt s hδ] with K hK hdiag
  intro A hA
  have hc := patternCost_pos (show 0 < A+1 by positivity)
  have he : 0 < δ^2 / (2 * patternCost (A+1)) := by positivity
  obtain ⟨R,hR,herr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (eventually_loss_uniformity (by positivity : 0 < (2:ℕ)^s) he)).exists
  refine ⟨gain s R A δ, gain_pos s hR hA hδ, ?_⟩
  filter_upwards [eventually_ge_atTop (threshold (2^s) R), eventually_ge_atTop (200^4:ℕ)]
    with P hp hP
  intro H J B hj hH hratio hsup hB hlarge
  exact band_rows_lower hs hK hR hp hP hj hH hA hratio hsup hB hδ
    (fun hq => herr hp hq 0 _) hdiag hlarge

end Chowla.Extract
