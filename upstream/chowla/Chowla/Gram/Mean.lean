module

public import Chowla.Gram.Envelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Averaging over the two independent periods after clipping -/

@[expose] public section
noncomputable section
open Finset Function
open scoped ComplexConjugate

namespace Chowla.Gram
open Erase (periodMean modulus modulus_pos)
open Levels Levels.Band Levels.Harmonic

variable {H q : ℕ} {P Q : Finset ℕ} {T ρ α t B C : ℝ}
  {W : Waves} {D : Finset Word} {b : ℕ → ℝ}

lemma pm_defect (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean q (fun y => defect ρ T (b y)) ≤ ρ*B + C/T := by
  unfold defect
  rw [pm_add,pm_mul]
  refine add_le_add (mul_le_mul_of_nonneg_left hl hρ) ?_
  conv_lhs => simp only [div_eq_mul_inv]
  rw [pm_mul',← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right hu ht

lemma pm_error (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hρ : 0 ≤ ρ) (ht : 0 ≤ T)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) (H : ℕ) :
    periodMean (modulus P*q) (error P H ρ T b) ≤ H * (2 * (ρ*B + C/T)) := by
  let f := fun z => |gap P z|
  let g := fun z => defect ρ T (b z)
  have hf : Periodic f (modulus P) := fun z => congrArg abs (gap_periodic P z)
  have hg : Periodic g q := fun z => congrArg (defect ρ T) (hb z)
  have hp' : Periodic (fun z => f z * g z) (modulus P*q) := by
    have hh : Periodic f (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hf.nsmul q
    have hh' : Periodic g (modulus P*q) := by
      simpa only [nsmul_eq_mul,Nat.cast_id] using hg.nsmul (modulus P)
    exact fun z => congrArg₂ (· * ·) (hh z) (hh' z)
  change periodMean _ (fun z => ∑ v ∈ range H, f (z+v) * g (z+v)) ≤ _
  rw [pm_sum _ _ (fun v z => f (z+v) * g (z+v))]
  have he (v : ℕ) : periodMean (modulus P*q) (fun z => f (z+v) * g (z+v)) =
      periodMean (modulus P) f * periodMean q g :=
    (pm_shift hp' v).trans (pm_independent (modulus_pos hp) hq hc hf hg)
  simp_rw [he]
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (pm_gap_abs hp hs) (pm_defect hρ ht hl hu)
      (pm_nonneg fun _ => defect_nonneg hρ ht _) (by norm_num)) (Nat.cast_nonneg _)

/-- Error in units of the block length. The last two parameters bound
the first absolute moment and the second moment of the other factor. -/
def blockPrice (d : ℕ) (α ρ T t B C : ℝ) :=
  rowPrice d α T t + 2 * (ρ*B+C/T)

lemma pm_main [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    periodMean (modulus P*q) (fun z => main P H D T b z z) ≤
      H * rowPrice D.card α T t := by
  rw [pm_split (modulus_pos hp) hq hc (main P H D T b)
    (main_periodic_left P H D T b) (main_periodic_right P H D T hb)]
  apply le_trans _ (pm_const hq ((H:ℝ) * rowPrice D.card α T t)).le
  refine pm_mono fun y => ?_
  have ha (d : D) (v : ℕ) (hv : v ∈ range H) :
      ‖(trim T (b (y+v)) : ℂ) * conj (d.val v)‖ ≤ T := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hn.bound d.val d.property v hv)).trans
      (abs_trim hT _)
  simpa only [Fintype.card_coe,main] using gap_max hh hp hs hα hsize hT ht ht'
    (fun (d : D) v => (trim T (b (y+v)) : ℂ) * conj (d.val v)) ha

lemma pm_envelope [Nonempty D] (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 ≤ T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    periodMean (modulus P*q) (envelope P H D ρ T b) ≤
      H * blockPrice D.card α ρ T t B C := by
  unfold envelope
  rw [pm_add,blockPrice,mul_add]
  exact add_le_add (pm_main hn hh hp hs hq hc hb hα hsize hT ht ht')
    (pm_error hp hs hq hc hb hn.nonneg hT hl hu H)

/-- Supply a nonnegative periodic sliding envelope on all starts.
This form also allows weighted averages over auxiliary residues. -/
def HasEnvelope (W : Waves) (H : ℕ) (f : Word) (q : ℕ) (u : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ z, 0 ≤ M z) ∧ Periodic M q ∧ (∀ z, Sliding.Envelope W f z H (M z)) ∧
    periodMean q M ≤ H*u

theorem independent_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : 0 < q) (hc : (modulus P).Coprime q) (hb : Periodic b q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1)
    (hl : periodMean q (fun y => |b y|) ≤ B)
    (hu : periodMean q (fun y => (b y)^2) ≤ C) :
    HasEnvelope W H (fun n => ((gap P n * b n : ℝ):ℂ)) (modulus P*q)
      (blockPrice D.card α ρ T t B C) := by
  let _ : Nonempty D := hn.nonempty.to_subtype
  exact ⟨envelope P H D ρ T b, envelope_nonneg P H D hn.nonneg hT.le b,
    envelope_periodic P H D ρ T hb, envelope_bound hn hT P b,
    pm_envelope hn hh hp hs hq hc hb hα hsize hT.le ht ht' hl hu⟩

/-- A pair of disjoint prime bands, as used on the two lower levels. -/
theorem two_envelope (hn : Net W H D ρ) (hh : 0 < H)
    (hp : ∀ p ∈ P, Nat.Prime p) (hs : P.Nonempty)
    (hq : ∀ p ∈ Q, Nat.Prime p) (hs' : Q.Nonempty) (hd : Disjoint P Q)
    (hα : 0 ≤ α) (hsize : RowSize P H α) (hT : 0 < T)
    (ht : 0 < t) (ht' : t*(α*T) ≤ 1) :
    HasEnvelope W H (fun n => ((gap P n * gap Q n : ℝ):ℂ)) (modulus P*modulus Q)
      (blockPrice D.card α ρ T t 2 (1 / mass Q)) :=
  independent_envelope hn hh hp hs (modulus_pos hq) (coprime_moduli hp hq hd)
    (gap_periodic Q) hα hsize hT ht ht' (pm_gap_abs hq hs') (pm_gap_sq hq hs')

end Chowla.Gram
