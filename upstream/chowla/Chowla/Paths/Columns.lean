module

public import Chowla.Paths.Kernel

/-! # Choosing a column with few bad pairs

These arguments work for an arbitrary relation on a finite weighted vertex set.
The two-step kernel counts common neighbours without requiring distinct vertices.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} {w : ℝ} {D : α → α → ℝ}
  {A s t : Finset α}

/-- A zero-one relation, vanishing outside the specified set of rows. -/
structure Relation (D : α → α → ℝ) (A : Finset α) : Prop where
  symm : ∀ x y, D x y = D y x
  bits : ∀ x y, D x y = 0 ∨ D x y = 1
  support : ∀ x y, D x y = 1 → x ∈ A

theorem Relation.nonneg (hd : Relation D A) (x y : α) : 0 ≤ D x y := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.le (hd : Relation D A) (x y : α) : D x y ≤ 1 := by
  rcases hd.bits x y with h | h <;> simp [h]

theorem Relation.deg_nn (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    0 ≤ deg w D x s := avg_nonneg hw fun y _ => hd.nonneg x y

theorem Relation.deg_mass (hd : Relation D A) (hw : 0 ≤ w) (x : α) (s : Finset α) :
    deg w D x s ≤ mass w s := avg_le_mass hw fun y _ => hd.le x y

variable [Fintype α]

def col (D : α → α → ℝ) (z : α) : Finset α := univ.filter fun x => D x z = 1

theorem col_subset (hd : Relation D A) (z : α) : col D z ⊆ A := by
  intro x hx
  exact hd.support x z (mem_filter.mp hx).2

theorem avg_col (hd : Relation D A) (w : ℝ) (z : α) (f : α → ℝ) :
    avg w (col D z) f = avg w univ (fun x => D x z * f x) := by
  unfold col avg
  rw [sum_filter]
  congr 1
  exact sum_congr rfl fun x _ => by rcases hd.bits x z with h|h <;> simp [h]

theorem col_mass (hd : Relation D A) (w : ℝ) (z : α) :
    mass w (col D z) = deg w D z univ := by
  have h := avg_col hd w z (fun _ => 1)
  simp only [avg_const, mul_one] at h
  exact h.trans (avg_congr fun x _ => hd.symm x z)

/-- Mark pairs with common-neighbour mass below the given threshold. -/
def bad (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) : ℝ :=
  if two w D x y < v then 1 else 0

theorem bad_nn (w : ℝ) (D : α → α → ℝ) (v : ℝ) (x y : α) :
    0 ≤ bad w D v x y := by
  unfold bad; split <;> simp

theorem bad_mass_le (hw : 0 ≤ w) (v : ℝ) {s' t' : Finset α}
    (hs : s ⊆ s') (ht : t ⊆ t') :
    edges w (bad w D v) s t ≤ edges w (bad w D v) s' t' :=
  (avg_le hw (fun x _ => avg_mono hw ht fun y _ => bad_nn w D v x y)).trans
    (avg_mono hw hs fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y)

theorem col_pairs (hd : Relation D A) (B : α → α → ℝ) (w : ℝ) :
    avg w univ (fun z => edges w B (col D z) (col D z)) =
      avg w univ (fun x => avg w univ (fun y => two w D x y * B x y)) := by
  have h (z : α) : edges w B (col D z) (col D z) =
      avg w univ (fun x => avg w univ (fun y => D x z * D y z * B x y)) := by
    rw [edges, avg_col hd]
    apply avg_congr
    intro x _
    rw [deg, avg_col hd, ← mul_avg]
    exact avg_congr fun _ _ => (mul_assoc _ _ _).symm
  simp_rw [h]
  rw [avg_comm w univ univ (fun z x => avg w univ (fun y => D x z * D y z * B x y))]
  apply avg_congr
  intro x _
  rw [avg_comm w univ univ (fun z y => D x z * D y z * B x y)]
  exact avg_congr fun y _ => avg_mul _ _ _ _

theorem bad_pairs_mean (hd : Relation D A) (hw : 0 ≤ w) {v : ℝ} (hv : 0 ≤ v) :
    avg w univ (fun z => edges w (bad w D v) (col D z) (col D z)) ≤
      mass w (univ : Finset α) * (mass w (univ : Finset α) * v) := by
  rw [col_pairs hd]
  have hf (x y : α) : two w D x y * bad w D v x y ≤ v := by
    unfold bad
    split
    · rename_i hx
      simpa using hx.le
    · simpa using hv
  conv_rhs =>
    rw [← avg_const w (univ : Finset α) v,
        ← avg_const w (univ : Finset α) (avg w univ (fun _ : α => v))]
  exact avg_le hw fun x _ => avg_le hw fun y _ => hf x y

/-- A deterministic averaging version of the random-column choice. -/
theorem choose_col (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2)
    {κ σ v : ℝ} (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v)
    (hvs : 100 * v ≤ κ * σ ^ 2) (hdense : 4 * κ ≤ edges w D univ univ) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ edges w (bad w D v) U U ≤ σ ^ 2 / 2 := by
  by_contra! h
  have hi (z : α) :
      mass w (col D z) * σ ^ 2 ≤ κ * σ ^ 2 +
        4 * edges w (bad w D v) (col D z) (col D z) := by
    by_cases hu : κ ≤ mass w (col D z)
    · have hh := h _ (col_subset hd z) hu
      have h2 := (mass_mono hw (subset_univ (col D z))).trans hm
      linarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg σ), mul_pos hk (sq_pos_of_pos hs)]
    · have hh : 0 ≤ edges w (bad w D v) (col D z) (col D z) :=
        avg_nonneg hw fun x _ => avg_nonneg hw fun y _ => bad_nn w D v x y
      linarith [mul_le_mul_of_nonneg_right (not_le.mp hu).le (sq_nonneg σ)]
  have hi' := avg_le (s := univ) (f := fun z => mass w (col D z) * σ ^ 2)
    (g := fun z => κ * σ ^ 2 + 4 * edges w (bad w D v) (col D z) (col D z))
    hw (fun z _ => hi z)
  simp_rw [col_mass hd, avg_mul, avg_add, avg_const, mul_avg] at hi'
  have hbad := bad_pairs_mean hd hw hv
  have hm0 := mass_nonneg hw (univ : Finset α)
  have hmm : mass w (univ : Finset α) * (mass w (univ : Finset α) * v) ≤ 2 * (2 * v) :=
    mul_le_mul hm (mul_le_mul_of_nonneg_right hm hv) (mul_nonneg hm0 hv) (by norm_num)
  unfold edges at hdense
  linarith [hbad.trans hmm, mul_le_mul_of_nonneg_right hdense (sq_nonneg σ),
    mul_le_mul_of_nonneg_right hm (mul_pos hk (sq_pos_of_pos hs)).le, mul_pos hk (sq_pos_of_pos hs)]

theorem common_mass (hd : Relation D A) (w : ℝ) (s t : Finset α) :
    edges w (two w D) s t =
      avg w univ (fun z => deg w D z s * deg w D z t) := by
  have eq (x : α) : deg w (two w D) x t =
      avg w univ (fun z => D x z * deg w D z t) := by
    unfold deg two
    rw [avg_comm w t univ (fun y z => D x z * D y z)]
    exact avg_congr fun z _ => (avg_congr fun y _ =>
      congrArg (D x z * ·) (hd.symm y z)).trans (mul_avg _ _ _ _)
  unfold edges
  simp_rw [eq]
  rw [avg_comm w s univ (fun x z => D x z * deg w D z t)]
  exact avg_congr fun z _ => (avg_congr fun x _ =>
    congrArg (· * deg w D z t) (hd.symm x z)).trans (avg_mul _ _ _ _)

theorem good_pairs (hd : Relation D A) (hw : 0 ≤ w) (v : ℝ)
    (s t : Finset α) :
    (mass w s * mass w t - edges w (bad w D v) s t) * v ≤ edges w (two w D) s t := by
  have hp (x y : α) : (1 - bad w D v x y) * v ≤ two w D x y := by
    unfold bad
    split
    · have h : 0 ≤ two w D x y :=
        avg_nonneg hw fun z _ => mul_nonneg (hd.nonneg x z) (hd.nonneg y z)
      simpa using h
    · rename_i h
      simpa using le_of_not_gt h
  have h := avg_le (s := s)
    (f := fun x => avg w t (fun y => (1 - bad w D v x y) * v))
    (g := fun x => deg w (two w D) x t) hw fun x _ => avg_le hw (fun y _ => hp x y)
  simp only [avg_mul, avg_sub, avg_const, mul_one] at h
  exact h

end Chowla.Paths
