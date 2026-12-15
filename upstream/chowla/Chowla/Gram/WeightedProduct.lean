module

public import Chowla.Gram.LawWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! # Weighted off-diagonal estimates on the shorter-prime scale

The old mark can stay in the Gram pairing. Its second moment is used
only for clipping. Keep the covering mesh separate from the entropy
parameter so the mesh may improve arbitrarily slowly.
-/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic
open Law (primes markMean markMean_nonneg)

variable {H h : ℕ} {P Q : Finset ℕ} {R ρ r : ℝ} {W : Waves} {d : ℕ}

/-- Product of the second centered mark and the old weight. -/
def oldGap (H : ℕ) (Q : Finset ℕ) (z : ℕ) := gap Q z * markMean H 0 z

lemma oldGap_periodic (H : ℕ) (Q : Finset ℕ) :
    Periodic (oldGap H Q) (modulus Q * oldPeriod H) := by
  have h₁ : Periodic (gap Q) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using (gap_periodic Q).nsmul (oldPeriod H)
  have h₂ : Periodic (markMean H 0) (modulus Q * oldPeriod H) := by
    simpa only [nsmul_eq_mul,Nat.cast_id] using (old_periodic H).nsmul (modulus Q)
  exact fun z => congrArg₂ (· * ·) (h₁ z) (h₂ z)

lemma oldGap_abs (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => |oldGap H Q y|) ≤ 2 := by
  have he : (fun y => |oldGap H Q y|) = (fun y => |gap Q y| * markMean H 0 y) := by
    funext y
    rw [oldGap,abs_mul,abs_of_nonneg (markMean_nonneg H 0 _)]
  have hf : Periodic (fun y => |gap Q y|) (modulus Q) :=
    fun y => congrArg abs (gap_periodic Q y)
  rw [he,pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H),old_mean hH,mul_one]
  exact pm_gap_abs hq hs

lemma oldGap_sq (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => (oldGap H Q y)^2) ≤
      oldBound H / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  have hg : Periodic (fun y => markMean H 0 y ^ 2) (oldPeriod H) :=
    fun y => congrArg (· ^ 2) (old_periodic H y)
  simp only [oldGap,mul_pow]
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf hg]
  exact (mul_le_mul (pm_gap_sq hq hs) (old_second hH)
    (pm_nonneg fun _ => sq_nonneg _) (by have := mass_pos hq hs; positivity)).trans_eq (by ring)

/-- Weighted diagonal, using the old mark just once. -/
lemma oldGap_diagonal (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hH : (primes H).Nonempty) (hd : Disjoint Q (primes H)) :
    periodMean (modulus Q * oldPeriod H) (fun y => gap Q y ^ 2 * markMean H 0 y) ≤
      1 / mass Q := by
  have hf : Periodic (fun y => gap Q y ^ 2) (modulus Q) :=
    fun y => congrArg (· ^ 2) (gap_periodic Q y)
  rw [pm_independent (modulus_pos hq) (old_pos H)
    (coprime_moduli hq (old_prime H) hd) hf (old_periodic H), old_mean hH, mul_one]
  exact pm_gap_sq hq hs

/-- The mesh may be fixed first and R subsequently taken as large as needed. -/
def LooseNet (W : Waves) (h : ℕ) (R ρ : ℝ) : Prop :=
  ∃ D : Finset Word, Net W h D ρ ∧ Real.log (4 * (D.card:ℝ)^2) ≤ R

lemma loose_price (hr : 1 ≤ R) (hd : Real.log (4 * (d:ℝ)) ≤ R) :
    blockPrice d (1/R^8) (2*ρ) (R^2) (R^2) 2 R ≤ 8/R + 8*ρ := by
  have h : 0 < R := zero_lt_one.trans_le hr
  unfold blockPrice rowPrice
  calc
    _ ≤ 2*R/R^2 + 4*R^2*(1/R^8)*(R^2)^2 + 2*(2*ρ*2 + R/R^2) := by gcongr
    _ = 4/R + 4/R^2 + 8*ρ := by field_simp; ring
    _ ≤ 8/R + 8*ρ := by
      gcongr
      field_simp
      linarith

lemma old_mass_le (hq : ∀ p ∈ Q, Nat.Prime p) (hs : Q.Nonempty)
    (hm : oldBound H / mass Q ≤ R) : (mass Q)⁻¹ ≤ R := by
  have hh : 1 ≤ oldBound H := le_add_of_nonneg_right (by positivity)
  rw [← one_div]
  exact (div_le_div_of_nonneg_right hh (mass_pos hq hs).le).trans hm

theorem weighted_envelope (hn : LooseNet W h R ρ) (hh : 0 < h) (hr : 1 ≤ R)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hm : oldBound H / mass P ≤ R) (hl : ∀ p ∈ P, 2/(p:ℝ)+1/(h:ℝ) ≤ 1/R^9)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty)
    (hm' : oldBound H / mass Q ≤ R) (hd : Disjoint P Q)
    (hH : (primes H).Nonempty) (hd₁ : Disjoint P (primes H)) (hd₂ : Disjoint Q (primes H)) :
    HasEnvelope (products W) h (fun n => ((gap P n * oldGap H Q n:ℝ):ℂ))
      (modulus P * (modulus Q * oldPeriod H)) (8/R + 8*ρ) := by
  obtain ⟨D,hD,hcard⟩ := hn
  obtain ⟨E,he,hn'⟩ := hD.products
  have hpos : 0 < E.card := card_pos.mpr hn'.nonempty
  have hc : Real.log (4 * (E.card:ℝ)) ≤ R :=
    (Real.log_le_log (by positivity : (0:ℝ) < 4*E.card)
      (mul_le_mul_of_nonneg_left (show (E.card:ℝ) ≤ (D.card:ℝ)^2 by exact_mod_cast he)
        (by norm_num))).trans hcard
  have h : 0 < R := zero_lt_one.trans_le hr
  have ht : R^2 * (1/R^8 * R^2) ≤ 1 := by
    rw [show R^2 * (1/R^8 * R^2) = 1/R^4 by field_simp]
    exact div_le_self zero_le_one (one_le_pow₀ hr)
  exact (independent_envelope hn' hh hp hs (Nat.mul_pos (modulus_pos hq) (old_pos H))
    ((coprime_moduli hp hq hd).mul_right (coprime_moduli hp (old_prime H) hd₁))
    (oldGap_periodic H Q) (by positivity) (scale_row hr hp (old_mass_le hp hs hm) hl)
    (by positivity) (by positivity) ht (oldGap_abs hq hs' hH hd₂)
    ((oldGap_sq hq hs' hH hd₂).trans hm')).mono (loose_price hr hc)

end Chowla.Gram
