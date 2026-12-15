module

public import Chowla.Entropy.Loss

/-! # Replacing the residue marginal while retaining the conditional word law

The map `b` reads the residue from a message and `d` supplies a default
message over each residue. This makes the replacement a probability law
even over residues of zero conditional probability.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

section Atom

variable {M B : Type*} [Fintype M] [DecidableEq B] {u : M → ℝ} {b : M → B}

lemma atom_nonneg (hu : ∀ i, 0 ≤ u i) (t : B) : 0 ≤ atom u b t :=
  sum_nonneg fun i _ => ite_nonneg (hu i) le_rfl

lemma le_atom (hu : ∀ i, 0 ≤ u i) (i : M) : u i ≤ atom u b (b i) := by
  have h := single_le_sum (f := fun j => if b j = b i then u j else 0)
    (fun j _ => ite_nonneg (hu j) le_rfl) (mem_univ i)
  simpa only [atom, ite_true] using h

lemma sum_atom_mul [Fintype B] (u : M → ℝ) (b : M → B) (f : B → ℝ) :
    (∑ t, atom u b t * f t) = ∑ i, u i * f (b i) := by
  simp only [atom, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

lemma sum_atom [Fintype B] (u : M → ℝ) (b : M → B) : (∑ t, atom u b t) = ∑ i, u i := by
  simpa only [mul_one] using sum_atom_mul u b (fun _ => 1)

lemma atom_prob {Ω R : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq M]
    (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (b : M → B) :
    atom (prob p G Y x) b = prob p G (b ∘ Y) x := by
  funext t
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := Y)
    (fun i => if b i = t then 1 else 0) x
  simpa only [atom, prob, Function.comp_def, mul_ite, mul_one, mul_zero] using h.symm

end Atom

section Kernel

variable {M B : Type*} [Fintype M] [DecidableEq B] [DecidableEq M]
  {u : M → ℝ} {b : M → B} {d : B → M} {v : B → ℝ}

/-- The conditional mass of a message given its own residue, using `d` on
a null residue. Summing along any fibre gives one when `b ∘ d = id`. -/
def fiberDensity (u : M → ℝ) (b : M → B) (d : B → M) (i : M) : ℝ :=
  if atom u b (b i) = 0 then (if i = d (b i) then 1 else 0) else u i / atom u b (b i)

/-- Change the residue marginal to `v`, preserving the conditional kernel. -/
def replaceLaw (u : M → ℝ) (b : M → B) (d : B → M) (v : B → ℝ) (i : M) : ℝ :=
  fiberDensity u b d i * v (b i)

lemma fiberDensity_nonneg (hu : ∀ i, 0 ≤ u i) (i : M) : 0 ≤ fiberDensity u b d i := by
  unfold fiberDensity
  split
  · split <;> norm_num
  exact div_nonneg (hu i) (atom_nonneg hu _)

lemma replaceLaw_nonneg (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    0 ≤ replaceLaw u b d v i := mul_nonneg (fiberDensity_nonneg hu i) (hv _)

lemma atom_fiberDensity (hd : ∀ t, b (d t) = t) (u : M → ℝ) (t : B) :
    atom (fiberDensity u b d) b t = 1 := by
  by_cases ht : atom u b t = 0
  · calc
      _ = ∑ i, if i = d t then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t
        · simp [fiberDensity, hi, ht]
        have h : i ≠ d t := fun h => hi (h ▸ hd t)
        simp [hi, h]
      _ = 1 := by simp
  · calc
      _ = (∑ i, if b i = t then u i else 0) / atom u b t := by
        rw [div_eq_mul_inv, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : b i = t <;> simp [hi, fiberDensity, ht, div_eq_mul_inv]
      _ = 1 := div_self ht

lemma atom_replaceLaw (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    atom (replaceLaw u b d v) b = v := by
  funext t
  calc
    _ = atom (fiberDensity u b d) b t * v t := by
      unfold atom
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : b i = t <;> simp [hi, replaceLaw]
    _ = _ := by rw [atom_fiberDensity hd, one_mul]

lemma sum_replaceLaw [Fintype B] (hd : ∀ t, b (d t) = t) (u : M → ℝ) (v : B → ℝ) :
    (∑ i, replaceLaw u b d v i) = ∑ t, v t := by
  rw [← sum_atom _ b, atom_replaceLaw hd]

lemma fiberDensity_mul_atom (hu : ∀ i, 0 ≤ u i) (i : M) :
    fiberDensity u b d i * atom u b (b i) = u i := by
  by_cases hi : atom u b (b i) = 0
  · rw [hi, mul_zero]
    exact (hu i).antisymm ((le_atom hu i).trans_eq hi)
  simp only [fiberDensity, ite_eq_right hi, div_mul_cancel₀ _ hi]

lemma retain_replaceLaw (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    u i * (1 - loss (atom u b (b i)) (v (b i))) ≤ replaceLaw u b d v i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (atom_nonneg (b := b) hu (b i)) (hv (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

lemma retain_replaceLaw_rev (hu : ∀ i, 0 ≤ u i) (hv : ∀ t, 0 ≤ v t) (i : M) :
    replaceLaw u b d v i * (1 - loss (v (b i)) (atom u b (b i))) ≤ u i := by
  have h := mul_le_mul_of_nonneg_left (retain_le (hv (b i)) (atom_nonneg (b := b) hu (b i)))
    (fiberDensity_nonneg (b := b) (d := d) hu i)
  rwa [← mul_assoc, fiberDensity_mul_atom hu] at h

/-- The total variation cost is precisely that of the change of residues. -/
lemma replaceLaw_cost [Fintype B] (hu : ∀ i, 0 ≤ u i) (hd : ∀ t, b (d t) = t) (v : B → ℝ) :
    (∑ i, |u i - replaceLaw u b d v i|) = ∑ t, |atom u b t - v t| := by
  calc
    _ = ∑ i, fiberDensity u b d i * |atom u b (b i) - v (b i)| := by
      refine sum_congr rfl fun i _ => ?_
      rw [← abs_of_nonneg (fiberDensity_nonneg (b := b) (d := d) hu i), ← abs_mul,
        mul_sub, fiberDensity_mul_atom hu]
      rfl
    _ = ∑ t, atom (fiberDensity u b d) b t * |atom u b t - v t| :=
      (sum_atom_mul _ b (fun t => |atom u b t - v t|)).symm
    _ = _ := by simp [atom_fiberDensity hd]

end Kernel

lemma uniformLaw_nonneg {B : Type*} [Fintype B] (t : B) : 0 ≤ uniformLaw B t := by
  unfold uniformLaw
  positivity

lemma uniformLaw_pos {B : Type*} [Fintype B] (t : B) : 0 < uniformLaw B t := by
  have h : 0 < (Fintype.card B : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨t⟩
  exact inv_pos.mpr h

lemma sum_uniformLaw (B : Type*) [Fintype B] [Nonempty B] : (∑ t, uniformLaw B t) = 1 := by
  have h : 0 < (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [uniformLaw, sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ h.ne']

end Chowla.Entropy

