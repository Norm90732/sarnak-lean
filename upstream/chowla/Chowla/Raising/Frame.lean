module

public import Chowla.Raising.Stage

/-! # Complete periods inside a harmonic window

The sampled cells have length `N` times the product of the primes.
We keep complete cells intersecting the support window. The grid error
fits in the spare width and the reciprocal weight is frozen across each
cell. No partial summation over residue classes is then needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Raise.Stage
open Levels Entropy Entropy.Row

variable (S : Stage) (r : ℝ)

def radius := (2:ℝ)^(r+S.ξ)

def cells : Finset ℕ :=
  (Iic ⌈S.Y * S.radius r⌉₊).filter fun i =>
    (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r

def total : ℝ := ∑ i ∈ S.cells r, 1 / (i:ℝ)

abbrev Sample := (S.cells r) × Fin S.Q

/-- Sample a cell with reciprocal weights, then a block uniformly within it. -/
def prob (x : S.Sample r) : ℝ := (1 / x.1.val : ℝ) / S.total r * uniformLaw (Fin S.Q) x.2

/-- Valid window and stage for one lower test. -/
structure Frame : Prop extends S.Valid where
  lo : 1 ≤ r
  hi : r ≤ 3

variable {S r}

namespace Frame

lemma rad_one (f : S.Frame r) : 1 ≤ S.radius r :=
  Real.one_le_rpow (by norm_num) (by linarith [f.lo, f.width])

lemma rad_max (f : S.Frame r) : S.radius r ≤ 16 := by
  have e : r + S.ξ ≤ 4 := by linarith [f.hi, f.narrow]
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) e).trans (by norm_num)

lemma mem (f : S.Frame r) (i : ℕ) :
    i ∈ S.cells r ↔
      (i:ℝ) * S.span ≤ S.Y * S.radius r ∧ S.Y ≤ ((i:ℝ) * S.span + S.span) * S.radius r := by
  rw [cells, mem_filter, mem_Iic]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have h₁ : (1 : ℝ) ≤ S.span := by exact_mod_cast f.spanpos
  have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg i) h₁).trans (h.1.trans (Nat.le_ceil _))
  exact_mod_cast h₂

lemma cells_nonempty (f : S.Frame r) : (S.cells r).Nonempty := by
  have hp : (0:ℝ) < S.span := Nat.cast_pos.mpr f.spanpos
  have h₁ := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg f.Ypos.le hp.le))
  have h₂ := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (S.Y / S.span))
  rw [add_mul, one_mul] at h₂
  exact ⟨_, (f.mem _).mpr ⟨h₁.trans (le_mul_of_one_le_right f.Ypos.le f.rad_one),
    h₂.le.trans (le_mul_of_one_le_right (by positivity) f.rad_one)⟩⟩

lemma cell_bounds (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    S.Y ≤ 32 * ((i:ℝ) * S.span) ∧ (i:ℝ) * S.span ≤ 16 * S.Y := by
  obtain ⟨hl,hu⟩ := (f.mem i).mp hi
  have h₁ := mul_le_mul_of_nonneg_left f.rad_max
    (show 0 ≤ (i:ℝ) * S.span + S.span by positivity)
  have h₂ := mul_le_mul_of_nonneg_left f.rad_max f.Ypos.le
  constructor <;> linarith [f.span_le]

lemma cell_pos (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) : 0 < i := by
  have h := (f.cell_bounds hi).1
  by_contra! h₀
  have hz : i = 0 := by omega
  rw [hz, Nat.cast_zero, zero_mul, mul_zero] at h
  exact f.Ypos.not_ge h

lemma window (f : S.Frame r) : Window (S.cells r) 512 := by
  refine ⟨fun _ hi => f.cell_pos hi, ?_⟩
  intro i hi j hj
  have h : (i:ℝ) ≤ 512 * (j:ℝ) := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr f.spanpos : (0:ℝ) < S.span)
    linarith [(f.cell_bounds hi).2, (f.cell_bounds hj).1]
  exact_mod_cast h

lemma total_le (f : S.Frame r) : S.total r ≤ 512 := by
  simpa only [total, Nat.cast_ofNat] using f.window.harmonic

lemma total_pos (f : S.Frame r) : 0 < S.total r :=
  sum_pos (fun _ hi => one_div_pos.mpr (Nat.cast_pos.mpr (f.cell_pos hi))) f.cells_nonempty

lemma prob_nonneg (f : S.Frame r) (x : S.Sample r) : 0 ≤ S.prob r x :=
  mul_nonneg (div_nonneg (by positivity) f.total_pos.le) (uniformLaw_nonneg _)

lemma prob_sum (f : S.Frame r) : (∑ x, S.prob r x) = 1 := by
  let : Nonempty (Fin S.Q) := ⟨⟨0,f.Qpos⟩⟩
  rw [Fintype.sum_prod_type]
  simp only [prob, ← mul_sum, sum_uniformLaw, mul_one]
  rw [← sum_div, sum_coe_sort (S.cells r) (fun i => 1 / (i:ℝ))]
  exact div_self f.total_pos.ne'

lemma span_relative (f : S.Frame r) {i : ℕ} (hi : i ∈ S.cells r) :
    (S.span : ℝ) ≤ S.drift * ((i:ℝ) * S.span) := by
  rw [drift, div_mul_eq_mul_div, le_div_iff₀ f.Ypos]
  refine (mul_le_mul_of_nonneg_left (f.cell_bounds hi).1 (Nat.cast_nonneg _)).trans_eq ?_
  ring

lemma enlarged (f : S.Frame r) {i n : ℕ} (hi : i ∈ S.cells r)
    (hl : i * S.span ≤ n) (hu : n ≤ i * S.span + S.span) :
    S.Y ≤ (n:ℝ) * 2^(r+2*S.ξ) ∧ (n:ℝ) ≤ S.Y * 2^(r+2*S.ξ) := by
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hl
  have h₂ : (n:ℝ) ≤ (i:ℝ) * S.span + S.span := by exact_mod_cast hu
  have h₃ := (f.span_relative hi).trans
    (mul_le_mul_of_nonneg_right f.small (by positivity))
  have h₄ : (i:ℝ)*S.span + S.span ≤ (i:ℝ)*S.span * 2^S.ξ := by linarith
  have hr : (2:ℝ)^(r+2*S.ξ) = S.radius r * 2^S.ξ := by
    rw [show r + 2*S.ξ = r + S.ξ + S.ξ by ring, Real.rpow_add (by norm_num)]
    rfl
  rw [hr]
  have hrad : 0 ≤ S.radius r := zero_le_one.trans f.rad_one
  obtain ⟨h₅,h₆⟩ := (f.mem i).mp hi
  constructor
  · calc
      _ ≤ ((i:ℝ)*S.span * 2^S.ξ) * S.radius r := h₆.trans (mul_le_mul_of_nonneg_right h₄ hrad)
      _ = (i:ℝ)*S.span * (S.radius r * 2^S.ξ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
  · exact (h₂.trans h₄).trans ((mul_le_mul_of_nonneg_right h₅
      (by positivity : (0:ℝ) ≤ 2^S.ξ)).trans_eq (mul_assoc ..))

end Frame
end Chowla.Raise.Stage

