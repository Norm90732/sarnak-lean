module

public import Chowla.Extract.Quantitative
public import Chowla.Extract.Atoms
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Extracting the transposed progressions at the first scale

The initial correlation is the one on the original word of length P H.
The tested order is s. The order of the extracted progressions is 2^s.
All parameters in the loss are given before the length of the word. -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Extract
open Chowla.Reverse Chowla.Law Chowla.Sieve Chowla.Raise

variable {s u K P J H R d : ℕ} {B : ℤ → ℂ} {δ τ : ℝ} {W : IntegerWaves}

def shortLength (d u : ℕ) : ℕ := 2^(u+d)

def auxStep (H K : ℕ) : ℕ := H / (4*K)

def transposeDepth (c d u : ℕ) : ℕ := c * (precision u (u+d+3)+1)

def transposeGain (s c d u : ℕ) : ℝ :=
  ((2⁻¹:ℝ)^precision u (u+d+3) / loss (2^s) (transposeDepth c d u)) ^ (2^(2^s))

theorem transposeGain_pos {c : ℕ} (hc : 0 < c) (s d u : ℕ) :
    0 < transposeGain s c d u := by
  have hr : 0 < transposeDepth c d u := by unfold transposeDepth; positivity
  have hl := loss_pos (2^s) hr
  unfold transposeGain
  positivity

theorem auxStep_bounds (hK : 0 < K) (hH : 200^4 * (4*K) ≤ H) :
    200^4 ≤ auxStep H K ∧ 4*K*auxStep H K ≤ H ∧ H ≤ 8*K*auxStep H K := by
  have ha : 200^4 ≤ auxStep H K := (Nat.le_div_iff_mul_le (by positivity)).mpr hH
  have hb : H < (4*K)*(auxStep H K + 1) := by
    have hh := Nat.mod_add_div H (4*K)
    have hm := Nat.mod_lt H (by positivity : 0 < 4*K)
    unfold auxStep
    rw [mul_add, mul_one]
    omega
  have hc : auxStep H K + 1 ≤ 2 * auxStep H K := by omega
  refine ⟨ha,Nat.mul_div_le _ _,hb.le.trans ?_⟩
  exact (Nat.mul_le_mul_left (4*K) hc).trans_eq (by ring)


private theorem high_energy {v : ∀ _p : primes P, Fin (P*H) → ℂ}
    (hs : 0 < s) (hK : 0 < K) (hp : 200^4 ≤ P) (hj : 200^4 ≤ J)
    (hpad : 4*K*J ≤ H) (hsup : Supported (P*H) B) (hB : ∀ x, ‖B x‖ ≤ 1)
    (hδ : 0 ≤ δ) (hτ : 0 < τ) (hd : Direct W s K δ τ)
    (hv : Raise.LocalRows W.toWaves (primes P) (P*H) 1 v)
    (hc : 4*δ ≤ ‖finiteCorrelation (window (P*H)) B
      (fun x => 𝔼 p ∈ primes P, extend v p x)‖) :
    2 * (τ^(2^s) * δ) ≤ energy s K (P*H) (4*P*J*K) (primes P) (primes J) B := by
  have hj' : 0 < J := by omega
  have hp' : 0 < P := by omega
  have hH : 0 < H := lt_of_lt_of_le (by positivity) hpad
  have hL : 4*P*J*K ≤ P*H := by
    rw [show 4*P*J*K = P*(4*K*J) by ring]
    exact Nat.mul_le_mul_left _ hpad
  exact (hasRows_of_localRows hv).energy hsup hB hs hK hδ hτ hd (Nat.mul_pos hp' hH)
    (band_nonempty hp) (band_nonempty hj) hL (fun _ h => (mem_primes.mp h).2.pos)
    (fun _ h => (mem_primes.mp h).2.pos) (displacement K) hc

def orderOffset (s : ℕ) : ℕ := Nat.log 2 (diagonalCost s) + 1

/-- All short lengths, the auxiliary scale, and the sieve depth are chosen
before B and the local tests. The direct implication is needed only at the
chosen short length, and only on individual atoms. -/
theorem high_zero (hs : 0 < s) :
    ∃ c : ℕ, 0 < c ∧ ∀ {u P H : ℕ} {W : IntegerWaves} {δ τ : ℝ} {B : ℤ → ℂ}
      {v : ∀ _p : primes P, Fin (P*H) → ℂ},
      let d := orderOffset s
      let K := shortLength d u
      let J := auxStep H K
      let R := transposeDepth c d u
      200^4 * (4*K) ≤ H → 200^4 ≤ P → threshold (2^s) R ≤ P →
      Supported (P*H) B → (∀ x, ‖B x‖ ≤ 1) →
      0 ≤ δ → 0 < τ → (2⁻¹:ℝ)^u ≤ τ^(2^s) * δ → Direct W s K δ τ →
      Raise.LocalRows W.toWaves (primes P) (P*H) 1 v →
      4*δ ≤ ‖finiteCorrelation (window (P*H)) B (fun x => 𝔼 p ∈ primes P, extend v p x)‖ →
      transposeGain s c d u < rows (2^s) (padded (P*H) J) (primes J) B := by
  obtain ⟨c,hc,hcal⟩ := calibrated_rows hs
  refine ⟨c,hc,?_⟩
  intro u P H W δ τ B v d K J R hH hp hP hsup hB hδ hτ hcost hd hv hcorr
  have hK : 0 < K := by unfold K shortLength; positivity
  have hd' : diagonalCost s < 2^d :=
    Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) _
  have hk : diagonalCost s * 2^u < K := by
    rw [show K = 2^d * 2^u by unfold K shortLength; rw [Nat.add_comm, pow_add]]
    exact Nat.mul_lt_mul_of_pos_right hd' (by positivity)
  obtain ⟨hj,hpad,hupper⟩ := auxStep_bounds hK hH
  have hlow : 2*K*J ≤ H := (Nat.mul_le_mul_right J
    (Nat.mul_le_mul_right K (by decide : 2 ≤ 4))).trans hpad
  have hratio : (H:ℝ) ≤ 2^(u+d+3) * (J:ℝ) := by
    have he : 2^(u+d+3) = 8*K := by
      unfold K shortLength
      rw [pow_add, Nat.mul_comm]
      rfl
    exact_mod_cast (show H ≤ 2^(u+d+3)*J by rw [he]; exact hupper)
  have hen := high_energy hs hK hp hj hpad hsup hB hδ hτ hd hv hcorr
  exact hcal hk (le_refl R) hP hp hj hlow hratio hsup hB
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 2)).trans hen)

end Chowla.Extract
