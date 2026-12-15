module

public import Chowla.Ascent.Divide
public import Chowla.Entropy.Average
public import Chowla.Sample.Start
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Block codes and normalized ordinary risk -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
namespace Chowla.Ascent

/-- A bounded code with a deterministic finite dictionary. -/
structure Code (H : ℕ) where
  book : Finset (Fin H → ℝ)
  read : ℕ → ℕ → Fin H → ℝ
  mem : ∀ X n, read X n ∈ book
  bound : ∀ word ∈ book, ∀ i, |word i| ≤ 1

namespace Code

variable {H : ℕ} (a : Code H)

def cost : ℝ := Real.log (2 * (a.book.card : ℝ))

theorem card_pos : 0 < a.book.card := Finset.card_pos.mpr ⟨_, a.mem 0 0⟩
theorem card_le_exp : (a.book.card : ℝ) ≤ Real.exp a.cost := by
  have h : 0 < (a.book.card : ℝ) := by exact_mod_cast a.card_pos
  rw [cost, Real.exp_log (by positivity)]
  linarith

theorem abs_le (X n : ℕ) (i : Fin H) : |a.read X n i| ≤ 1 :=
  a.bound _ (a.mem X n) i

theorem bdd (i : Fin H) : Bdd (fun X n => a.read X n i) :=
  ⟨1, fun X n => a.abs_le X n i⟩

end Code

/-- A residue weight that is stable on multiplication by units. -/
structure Weight where
  M : ℕ
  pos : 0 < M
  W : ℕ → ℝ
  nonneg : ∀ z, 0 ≤ W z
  periodic : Haar.Depends M W
  invariant : ∀ d, Nat.Coprime d M → ∀ z, W (d*z) = W z
  mass : ∀ (u : Cut) (k : ℕ), I u k (fun _ n => W n) ≤ k

namespace Weight

variable (w : Weight)

instance : NeZero w.M := ⟨w.pos.ne'⟩

theorem bdd : Bdd (fun _ n => w.W n) := w.periodic.bdd

theorem mean_le (u : Cut) {m : ℕ} [NeZero m] (hd : w.M ∣ m) :
    Haar.mean m w.W ≤ 1 := by
  have h := w.mass u 1
  rw [Haar.I_eq_mean u 1 m (w.periodic.of_dvd hd), Nat.cast_one, one_mul] at h
  exact h

theorem mean_block (u : Cut) (k H : ℕ) :
    I u k (fun _ n => ∑ v : Fin H, w.W (n+v)) ≤ (k : ℝ)*H := by
  rw [I_sum u k univ (fun v : Fin H => fun _ n => w.W (n+v))
    (fun v _ => (w.periodic.shift v).bdd)]
  simp only [I_shift u k w.bdd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (w.mass u k) (Nat.cast_nonneg _)

end Weight

variable {H t : ℕ} (u : Cut)

def blockLoss (f : Obs) (W : ℕ → ℝ) (a : Code H) : Obs :=
  fun X n => ∑ i : Fin H, W (n+i) * (f X (n+i) - a.read X n i)^2

/-- Mean square loss normalized by both the cutoff and the block length. -/
def err (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) : ℝ :=
  I u t (blockLoss f W a) / (t * (H : ℝ))

theorem err_eq_risk (t : ℕ) (f : Obs) (W : ℕ → ℝ) (a : Code H) :
    err u t f W a = Sample.risk u t H f W a.read / (t * (H : ℝ)) := rfl

variable {f : Obs} {W : ℕ → ℝ}

theorem blockLoss_bdd (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n)) :
    Bdd (blockLoss f W a) :=
  bdd_sum univ (fun i : Fin H => fun X n => W (n+i) * (f X (n+i) - a.read X n i)^2)
    (fun i _ => (hW.comp (· + i.val)).mul (((hf.comp (· + i.val)).sub (a.bdd i)).sq))

theorem blockLoss_nonneg (a : Code H) (f : Obs) (hW : ∀ z, 0 ≤ W z) (X n : ℕ) :
    0 ≤ blockLoss f W a X n :=
  sum_nonneg fun _ _ => mul_nonneg (hW _) (sq_nonneg _)

theorem err_nonneg (t : ℕ) (a : Code H) (hf : Bdd f) (hW : Bdd (fun _ n => W n))
    (hW₀ : ∀ z, 0 ≤ W z) : 0 ≤ err u t f W a :=
  div_nonneg (I_nonneg u t (blockLoss_bdd a hf hW) (blockLoss_nonneg a f hW₀)) (by positivity)

theorem err_mixture {ι : Type*} [Fintype ι] (t : ℕ) (w : ι → ℝ) (W : ι → ℕ → ℝ)
    (a : Code H) (hf : Bdd f) (hW : ∀ j, Bdd (fun _ n => W j n)) :
    (∑ j, w j * err u t f (W j) a) = err u t f (Haar.mixture w W) a := by
  have h (X n : ℕ) : blockLoss f (Haar.mixture w W) a X n =
      ∑ j, w j * blockLoss f (W j) a X n := by
    simp only [blockLoss, Haar.mixture, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  unfold err
  rw [show blockLoss f (Haar.mixture w W) a = _ from funext (fun X => funext (h X))]
  rw [I_sum u t univ (fun j X n => w j * blockLoss f (W j) a X n)
    (fun j _ => (bdd_const _).mul (blockLoss_bdd a hf (hW j))), sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [I_const_mul u t _ (blockLoss_bdd a hf (hW j)), mul_div_assoc]

end Chowla.Ascent
