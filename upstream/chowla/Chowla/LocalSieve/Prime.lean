module

public import Chowla.LocalSieve.Spacing
public import Chowla.Law.Band
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spacing of the nontrivial prime frequencies -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset Chowla.Law
open scoped ComplexConjugate BigOperators
namespace Chowla.LocalSieve

/-- The prime character of index a. -/
def root (p a : ℕ) : ℂ := e ((a : ℝ) / p)

private abbrev Index (P : ℕ) :=
  (p : primes P) × ↥((range p.val).erase 0)

private def frequency {P : ℕ} (i : Index P) : ℝ := (i.2.val : ℝ) / i.1.val

private theorem fraction_eq {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a < p) (hb : b < q) (ha₀ : a ≠ 0) (k : ℤ)
    (h : (a : ℤ)*q - b*p - k*p*q = 0) : p = q ∧ a = b := by
  have hd : (p : ℤ) ∣ (a : ℤ)*q := ⟨b+k*q, by linarith only [h]⟩
  have hd' : p ∣ a*q := by exact_mod_cast hd
  have hnp : ¬ p ∣ a := fun h => ha.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero ha₀) h)
  have hpq := (Nat.prime_dvd_prime_iff_eq hp hq).mp ((hp.dvd_mul.mp hd').resolve_left hnp)
  subst q
  have he : (a : ℤ) - b = p*k := by
    apply mul_right_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)
    linarith only [h]
  have hmod : b ≡ a [MOD p] := Nat.modEq_iff_dvd.mpr ⟨k,he⟩
  exact ⟨rfl,(hmod.eq_of_lt_of_lt hb ha).symm⟩

private theorem prime_spacing (P : ℕ) :
    Spaced (4*(P : ℝ)^2) (frequency (P := P)) := by
  rintro ⟨p,a⟩ ⟨q,b⟩ hne k
  obtain ⟨⟨_,hp⟩,hp'⟩ := mem_primes.mp p.property
  obtain ⟨⟨_,hq⟩,hq'⟩ := mem_primes.mp q.property
  obtain ⟨ha₀,ha⟩ := mem_erase.mp a.property
  have hb := mem_range.mp (mem_erase.mp b.property).2
  let num := (a.val : ℤ)*q.val - b.val*p.val - k*p.val*q.val
  have hnum : num ≠ 0 := by
    intro he
    obtain ⟨hpq,hab⟩ := fraction_eq hp' hq' (mem_range.mp ha) hb ha₀ k he
    have h : p = q := Subtype.ext hpq
    subst q
    exact hne (Sigma.ext rfl (heq_of_eq (Subtype.ext hab)))
  have hnum' := abs_pos.mpr hnum
  have hn : (1 : ℝ) ≤ |(num : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |num| by omega)
  have hp₀ : (0 : ℝ) < p.val := by exact_mod_cast hp'.pos
  have hq₀ : (0 : ℝ) < q.val := by exact_mod_cast hq'.pos
  have hfrac : (num : ℝ) = ((p.val : ℝ)*q.val) *
      ((a.val : ℝ)/p.val - (b.val : ℝ)/q.val - k) := by
    unfold num
    push_cast
    field_simp
  have hu : (p.val : ℝ)*q.val ≤ 4*(P : ℝ)^2 := by
    have hb' : (p.val : ℝ)*q.val ≤ 2*(P : ℝ)*(2*P) :=
      by exact_mod_cast Nat.mul_le_mul hp.le hq.le
    linarith only [hb']
  rw [hfrac, abs_mul, abs_of_pos (mul_pos hp₀ hq₀)] at hn
  exact hn.trans (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- The finite large sieve over all prime denominators in one dyadic band.
The zero frequency is omitted for each prime. -/
theorem prime_sieve (P : ℕ) {N : ℕ} (hN : 0 < N) (f : ℕ → ℂ) :
    (∑ p : primes P, ∑ a ∈ (range p.val).erase 0,
      ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2) ≤
      (32*(N : ℝ) + 64*(P : ℝ)^2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have h := large_sieve (by positivity) (prime_spacing P) hN f
  rw [Fintype.sum_sigma, show (16:ℝ) * (4*(P:ℝ)^2) = 64 * P^2 by ring] at h
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun p _ => ?_
  exact (sum_coe_sort ((range p.val).erase 0)
    (fun a => ‖∑ n ∈ range N, f n * root p.val a ^ n‖^2)).symm

end Chowla.LocalSieve
