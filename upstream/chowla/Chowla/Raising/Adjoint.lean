module

public import Chowla.Raising.Residue
public import Chowla.Raising.Freeze

/-! # Exact harmonic identities for single prime rows -/

@[expose] public section
noncomputable section
open Function Finset
open scoped ComplexConjugate

namespace Chowla.Raise

open Levels Levels.Harmonic Levels.Band Entropy.Row

lemma ip_self (a : Word) : ip a a = ((size a ^ 2 : ℝ) : ℂ) := by
  rw [ip, size_sq, cross, Complex.ofReal_tsum]
  exact tsum_congr fun n => by
    rw [term, ← Complex.normSq_apply, Complex.mul_conj, Complex.ofReal_div, Complex.ofReal_natCast]

lemma ip_cav_left {I : Type*} [Fintype I] (w : I → ℝ) (a : I → Word)
    {b : Word} (hb : HasFiniteSupport b) :
    ip (fun n => cav w (fun i => a i n)) b = cav w (fun i => ip (a i) b) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a i n * conj (b n) / (n : ℂ)) :=
    fun i _ => (ip_summable (a i) hb).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  exact tsum_congr fun n => by simp only [sum_mul, Finset.sum_div, mul_assoc, mul_div_assoc]

lemma ip_cav_right {I : Type*} [Fintype I] (w : I → ℝ) (a : Word)
    {b : I → Word} (hb : ∀ i, HasFiniteSupport (b i)) :
    ip a (fun n => cav w (fun i => b i n)) = cav w (fun i => ip a (b i)) := by
  have hs : ∀ i ∈ (univ : Finset I), Summable fun n : ℕ =>
      (w i : ℂ) * (a n * conj (b i n) / (n : ℂ)) :=
    fun i _ => (ip_summable a (hb i)).mul_left _
  simp only [ip, cav, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum hs]
  refine tsum_congr fun n => ?_
  simp only [map_sum, map_mul, Complex.conj_ofReal, mul_sum, Finset.sum_div]
  exact sum_congr rfl fun _ _ => by ring

/-- Substitution along the common multiple of two distinct prime rows. -/
lemma ip_lifted {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) (a : Word) :
    ip (lifted p a) (lifted q a) = ip (dilate q a) (dilate p a) := by
  let g := fun n : ℕ => lifted p a n * conj (lifted q a n) / (n:ℂ)
  have hi : Injective (fun m : ℕ => p*q*m) :=
    fun _ _ h => Nat.mul_left_cancel (Nat.mul_pos hp hq) h
  have hs : support g ⊆ Set.range (fun m : ℕ => p*q*m) := by
    intro n hn
    have hd₁ : p ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    have hd₂ : q ∣ n := by
      by_contra h
      exact hn (by simp [g, lifted, h])
    obtain ⟨m,hm⟩ := hcop.mul_dvd_of_dvd_of_dvd hd₁ hd₂
    exact ⟨m,hm.symm⟩
  change (∑' n, g n) = _
  rw [← hi.tsum_eq hs, ip]
  refine tsum_congr fun n => ?_
  have h₁ : p ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₂ : q ∣ p*q*n := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₃ : p*q*n/p = q*n := by rw [mul_assoc, Nat.mul_div_cancel_left _ hp]
  have h₄ : p*q*n/q = p*n := by rw [mul_comm p, mul_assoc, Nat.mul_div_cancel_left _ hq]
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [g, lifted, h₁, h₂, ite_true, h₃, h₄, map_mul, map_neg, map_natCast,
    Nat.cast_mul, dilate]
  field_simp

lemma lifted_window {X Y r ξ : ℝ} {p : ℕ} {a : Word}
    (hξ : 0 ≤ ξ) (hl : Y ≤ (p:ℝ)*X)
    (hu : (p:ℝ)*X ≤ Y * 2^ξ) (ha : InWindow X r a) :
    InWindow Y (r+ξ) (lifted p a) := by
  intro n hn
  have hd : p ∣ n := by
    by_contra h
    exact hn (by simp [lifted,h])
  have hv : a (n / p) ≠ 0 := fun h => hn (by simp [lifted, h])
  obtain ⟨h₁,h₂⟩ := ha _ hv
  have he : (p:ℝ) * ((n/p:ℕ):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  constructor
  · calc
      _ ≤ p * X := hl
      _ ≤ (p:ℝ) * (((n/p:ℕ):ℝ)*2^r) := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)
      _ = (n:ℝ)*2^r := by rw [← mul_assoc, he]
      _ ≤ _ := by
        rw [← mul_assoc]
        exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hξ)
  · calc
      _ = (p:ℝ)*((n/p:ℕ):ℝ) := he.symm
      _ ≤ p * (X * 2^r) := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _)
      _ ≤ Y * 2^ξ * 2^r := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by ring

lemma dilate_window {X r : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (ha : InWindow X r a) : InWindow (X / p) r (dilate p a) := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha (p*n) hn
  rw [Nat.cast_mul] at hl hu
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  constructor
  · rw [div_le_iff₀ hp']
    exact hl.trans_eq (by ring)
  · rw [div_mul_eq_mul_div, le_div_iff₀ hp', mul_comm]
    exact hu

lemma diagonal_bound {X r K : ℝ} {p : ℕ} {a : Word}
    (hp : 0 < p) (hX : 0 < X) (hr : r ≤ 3) (ha : InWindow X r a)
    (hb : ∀ n, ‖a n‖ ≤ K) :
    ‖ip (dilate p a) (dilate p a)‖ ≤ 64 * K^2 := by
  have hX' : 0 < X / p := div_pos hX (Nat.cast_pos.mpr hp)
  obtain ⟨T,hT,ht⟩ := (dilate_window hp ha).supported64 hX' hr
  rw [ip_self, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), size_eq_sum ht]
  calc
    _ ≤ ∑ n ∈ T, (1 / (n:ℝ)) * K^2 := by
      refine sum_le_sum fun n _ => ?_
      rw [term, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hb _) _)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by simpa using hT.harmonic) (sq_nonneg _)

end Chowla.Raise

