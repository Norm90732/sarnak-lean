module

public import Chowla.Ascent.Word
public import Chowla.Entropy.Ascend
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Raising the residue weight by a tuple of independent bins -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Weight

variable {ι : Type*} [Fintype ι] (w : Weight) {b : ι → Bin}

/-- The new weight uses the product of the old period and all bin primes. -/
def extend (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M) : Weight where
  M := w.M * Fixed.q b
  pos := Nat.mul_pos w.pos (Fixed.q_pos _)
  W := fun z => w.W z * Fixed.L b z
  nonneg := fun z => mul_nonneg (w.nonneg _) (Fixed.L_nonneg _ _)
  periodic := (w.periodic.of_dvd (dvd_mul_right _ _)).mul
    ((Fixed.L_dep b).of_dvd (dvd_mul_left _ _))
  invariant := by
    intro d hd z
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hd
    rw [w.invariant d h₁ z, (Fixed.L_flags b).mul
      (fun _ hp => h₂.symm.coprime_dvd_left (Fixed.prime_dvd_q b hp)) z]
  mass := by
    intro u k
    let : NeZero (w.M * Fixed.q b) := ⟨(Nat.mul_pos w.pos (Fixed.q_pos _)).ne'⟩
    have hL := hs.L_density (M := w.M * Fixed.q b) (dvd_mul_left _ _)
    have hm : w.M ∣ w.M * Fixed.q b := dvd_mul_right _ _
    have hw := w.periodic.of_dvd hm
    rw [Haar.I_eq_mean u k _ (hw.mul (hL.depends.of_dvd hL.divides)),
      Haar.mean_mul _ hm hL.divides hc.symm w.periodic hL.depends, hL.integral, mul_one]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (w.mean_le u hm)

theorem extend_bound {B R : ℝ} (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hw : ∀ z, w.W z ≤ B) (hR : Fixed.cap b ≤ R) (z : ℕ) :
    (w.extend hs hc).W z ≤ B * R^2 :=
  mul_le_mul (hw z) ((Fixed.L_le _ _).trans
    (pow_le_pow_left₀ (Fixed.cap_pos b).le hR 2))
    (Fixed.L_nonneg _ _) ((w.nonneg z).trans (hw z))

theorem d_dvd_q (b : ι → Bin) (c : Fixed.Choice b) : Fixed.d b c ∣ Fixed.q b :=
  prod_dvd_prod_of_dvd (fun i => (c i).val) (fun i => (b i).q)
    (fun i _ => (b i).dvd_q _)

theorem row_invariant (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (c : Fixed.Choice b) (z : ℕ) :
    w.W (Fixed.d b c * z) * Fixed.U b c (Fixed.d b c * z) = w.W z * Fixed.U b c z := by
  rw [w.invariant _ (hc.coprime_dvd_left (d_dvd_q b c)), hs.U_mul c]

theorem row_bdd (b : ι → Bin) (c : Fixed.Choice b) :
    Bdd (fun _ n => w.W n * Fixed.U b c n) := by
  let : NeZero (Fixed.q b) := ⟨(Fixed.q_pos b).ne'⟩
  exact w.bdd.mul (Fixed.U_dep b c).bdd

/-- Total normalized incidence weight on the block. -/
theorem block_mass (u : Cut) {t N : ℕ} (ht : 0 < t) (hN : 0 < N) :
    I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N, w.W (n+v) / N) ≤ 1 := by
  have hsum : Bdd (fun _ n => ∑ v : Fin N, w.W (n+v)) :=
    bdd_sum univ (fun v : Fin N => fun _ n => w.W (n+v))
      fun v _ => (w.periodic.shift v).bdd
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [I_const_mul u t _ (hsum.mul (bdd_const _)), I_mul_const u t hsum]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (w.mean_block u t N) (by positivity)) (by positivity))
  exact le_of_eq (by field_simp)

end Chowla.Ascent.Weight
