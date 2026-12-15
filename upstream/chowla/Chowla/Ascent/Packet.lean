module

public import Chowla.Ascent.Extend
public import Chowla.Ascent.Pull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Public residues and the tuple of row messages -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] {H N : ℕ}
  (w : Weight) (b : ι → Bin) (a : Code H)

abbrev Public := Fin (w.M * Fixed.q b)
abbrev Private := Fixed.Choice b → ↥a.book

def label (X n : ℕ) : Public w b × Private b a :=
  (⟨n % (w.M * Fixed.q b), Nat.mod_lt _ (Nat.mul_pos w.pos (Fixed.q_pos _))⟩,
    fun c => ⟨a.read X (base (Fixed.d b c) n), a.mem _ _⟩)

def messages (_ : Public w b) (c : Fixed.Choice b) (i : Private b a) : ↥a.book := i c

def read (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (_ : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) : ℝ :=
  L (Fixed.d b c) * x.val (index (Fixed.d_pos b c) (hsize c) v)

def lower (z : Public w b) (v : Fin N) : ℝ := w.W (z.val + v)

theorem read_bound (hsize : ∀ c, N ≤ Fixed.d b c * H)
    (z : Public w b) (v : Fin N) (c : Fixed.Choice b) (x : ↥a.book) :
    |read w b a hsize z v c x| ≤ 1 := by
  rw [read, abs_mul, abs_L_eq (Fixed.d_pos b c), one_mul]
  exact a.bound x.val x.property _

theorem residue (X n v : ℕ) :
    (label w b a X n).1.val + v ≡ n + v [MOD w.M * Fixed.q b] :=
  (Nat.mod_modEq n (w.M * Fixed.q b)).add_right v

theorem upper_at (X n : ℕ) (v : Fin N) :
    lower w b (label w b a X n).1 v *
      Fixed.L b ((label w b a X n).1.val + v) = w.W (n+v) * Fixed.L b (n+v) :=
  congrArg₂ (· * ·) (w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _)))
    (Fixed.L_dep b _ _ ((residue w b a X n v).of_dvd (dvd_mul_left _ _)))

variable [DecidableEq ι]

def weights (N : ℕ) : Public w b → Fin N → Fixed.Choice b → ℝ :=
  incidence (Fixed.r b) Fin.val (lower w b)

theorem mass (hs : Fixed.Separate b) (X n : ℕ) (v : Fin N) :
    rowMass (weights w b N (label w b a X n).1 v) =
      (w.W (n+v) * Fixed.L b (n+v)) / N := by
  apply Eq.trans (incidence_mass (Fixed.r b) Fin.val (lower w b)
    (fun i => (b i).prime) hs.sep (label w b a X n).1 v)
  exact congrArg (· / (N:ℝ)) (upper_at w b a X n v)

theorem at_position (X n : ℕ) (v : Fin N) (c : Fixed.Choice b) :
    weights w b N (label w b a X n).1 v c =
      (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N *
        (w.W (n+v) * Fixed.U b c (n+v) * Erase.mark (Fixed.d b c) (n+v)) := by
  let y := (label w b a X n).1.val + v
  have hw : w.W y = w.W (n+v) :=
    w.periodic _ _ ((residue w b a X n v).of_dvd (dvd_mul_right _ _))
  have hq : y ≡ n+v.val [MOD Fixed.q b] :=
    (residue w b a X n v).of_dvd (dvd_mul_left _ _)
  have hu := Fixed.U_dep b c _ _ hq
  have hd := Haar.Depends.mark (Fixed.d b c) _ _ (hq.of_dvd (Weight.d_dvd_q b c))
  change (Fintype.card (Fixed.Choice b) : ℝ)⁻¹ / N * w.W y *
    Erase.mark (Fixed.d b c) y * Fixed.U b c y = _
  rw [hw, hu, hd]
  ring

def input (u : Cut) (t : ℕ)
    (hsize : ∀ c, N ≤ Fixed.d b c * H) (f : Obs) : ℝ :=
  Ordinary.risk u t (fun _ _ => (t:ℝ)⁻¹) (label w b a) (weights w b N)
    (fun v X n => f X (n+v)) (readRows (messages w b a) (read w b a hsize))

theorem input_eq (u : Cut) (t : ℕ) (hsize : ∀ c, N ≤ Fixed.d b c * H) {f : Obs}
    (hf : UnitBound f) :
    input w b a u t hsize f = 𝔼 c : Fixed.Choice b,
      I u t (rowLoss (Fixed.d_pos b c) (hsize c)
        (fun z => w.W z * Fixed.U b c z) a f) / (t * (N:ℝ)) := by
  let F (c : Fixed.Choice b) := rowLoss (Fixed.d_pos b c) (hsize c)
    (fun z => w.W z * Fixed.U b c z) a f
  have hb (c) : Bdd (F c) :=
    rowLoss_bdd _ _ (w.row_bdd b c) _ hf.bdd
  rw [expect_eq_sum_div_card, ← sum_div, ← I_sum u t univ F (fun c _ => hb c)]
  have hs := bdd_sum univ F (fun c _ => hb c)
  rw [div_eq_mul_inv, div_eq_mul_inv, ← I_mul_const u t hs,
    ← I_mul_const u t (hs.mul (bdd_const _))]
  apply I_congr
  intro X n _ _
  simp only [at_position]
  simp only [readRows, Function.comp_apply, read, messages, F, rowLoss, label]
  rw [sum_comm]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun c _ => sum_congr rfl fun v _ => ?_
  rw [card_univ]
  ring

end Chowla.Ascent.Packet
