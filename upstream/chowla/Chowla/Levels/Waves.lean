module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-! # Costs on the closed convex hull of a family of waves

Operate on functions of a positive integer, extended to the naturals.
A word cut to one block is extended by zero elsewhere. Coordinatewise
convergence on such words is equivalent to convergence on the finite block.
The arguments use no metric or polynomial parameters of the nilmanifolds.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

abbrev Word := ℕ → ℂ

/-- Restrict to the interval (l,u] in the positive integers. -/
def cut (l u : ℕ) (a : Word) : Word :=
  fun n => if l < n ∧ n ≤ u then a n else 0

/-- Multiplicative restriction of a word. -/
def dilate (p : ℕ) (a : Word) : Word := fun n => a (p*n)

/-- Concrete properties required of single waves. The zero word and a
change of sign are allowed. These closure properties are pointwise. -/
structure Waves where
  atoms : Set Word
  zero : (0 : Word) ∈ atoms
  neg {a : Word} : a ∈ atoms → -a ∈ atoms
  restrict {a : Word} (l u : ℕ) : a ∈ atoms → cut l u a ∈ atoms
  dilate_mem {a : Word} {p : ℕ} : 0 < p → a ∈ atoms → dilate p a ∈ atoms
  bound {a : Word} : a ∈ atoms → ∀ n, ‖a n‖ ≤ 1

theorem cut_add (l u : ℕ) (a b : Word) :
    cut l u (a+b) = cut l u a + cut l u b := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_neg (l u : ℕ) (a : Word) : cut l u (-a) = -cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_smul (l u : ℕ) (t : ℝ) (a : Word) : cut l u (t • a) = t • cut l u a := by
  funext n
  by_cases h : l < n ∧ n ≤ u <;> simp [cut, h]

theorem cut_split {l m u : ℕ} (hl : l ≤ m) (hu : m ≤ u) (a : Word) :
    cut l u a = cut l m a + cut m u a := by
  funext n
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp_all

theorem continuous_cut (l u : ℕ) : Continuous (cut l u) := by
  apply continuous_pi
  intro n
  by_cases h : l < n ∧ n ≤ u
  · simpa only [cut, ite_eq_left h] using (continuous_apply n : Continuous fun a : Word => a n)
  · simp only [cut, ite_eq_right h]
    exact continuous_const

namespace Waves

variable {W : Waves} {a b : Word} {k l t : ℝ}

/-- The full closed convex hull for the pointwise topology. -/
def hull (W : Waves) : Set Word := closedConvexHull ℝ W.atoms

theorem mem_hull (ha : a ∈ W.atoms) : a ∈ W.hull := subset_closedConvexHull ha

theorem hull_zero (W : Waves) : (0 : Word) ∈ W.hull := mem_hull W.zero

/-- Continuous maps preserving convex combinations pass from atoms to their hull. -/
theorem hull_map (T : Word → Word) (hc : Continuous T)
    (hlin : ∀ (s t : ℝ) (x y : Word), T (s • x + t • y) = s • T x + t • T y)
    (hmem : ∀ x ∈ W.atoms, T x ∈ W.atoms) (ha : a ∈ W.hull) :
    T a ∈ W.hull := by
  have hsub : W.atoms ⊆ T ⁻¹' W.hull := fun x hx => mem_hull (hmem x hx)
  have hconv : Convex ℝ (T ⁻¹' W.hull) := by
    intro x hx y hy s t hs ht hst
    change T _ ∈ W.hull
    rw [hlin]
    exact convex_closedConvexHull hx hy hs ht hst
  exact closedConvexHull_min hsub hconv (isClosed_closedConvexHull.preimage hc) ha

theorem hull_neg (ha : a ∈ W.hull) : -a ∈ W.hull :=
  hull_map (fun a => -a) continuous_neg
    (by intros; simp [smul_neg, add_comm]) (fun _ => W.neg) ha

theorem hull_cut (ha : a ∈ W.hull) (l u : ℕ) : cut l u a ∈ W.hull :=
  hull_map (cut l u) (continuous_cut l u)
    (by intros; rw [cut_add, cut_smul, cut_smul]) (fun _ => W.restrict l u) ha

theorem hull_dilate (ha : a ∈ W.hull) {p : ℕ} (hp : 0 < p) : dilate p a ∈ W.hull :=
  hull_map (dilate p) (continuous_pi fun n => continuous_apply (p*n))
    (by intros; rfl) (fun _ => W.dilate_mem hp) ha

theorem hull_bound (ha : a ∈ W.hull) (n : ℕ) : ‖a n‖ ≤ 1 := by
  let C : Set Word := {x | ‖x n‖ ≤ 1}
  have hs : W.atoms ⊆ C := fun _ hw => W.bound hw n
  have hc : IsClosed C := isClosed_le (continuous_apply n).norm continuous_const
  have hv : Convex ℝ C := by
    intro x hx y hy u v hu hv huv
    change ‖x n‖ ≤ 1 at hx
    change ‖y n‖ ≤ 1 at hy
    change ‖u • x n + v • y n‖ ≤ 1
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
    linarith [mul_le_mul_of_nonneg_left hx hu, mul_le_mul_of_nonneg_left hy hv]
  exact closedConvexHull_min hs hv hc ha

/-- A scaled hull word, prior to choosing the alignment. -/
def Scaled (W : Waves) (k : ℝ) (a : Word) : Prop := ∃ x ∈ W.hull, a = k • x

namespace Scaled

theorem zero (W : Waves) (k : ℝ) : W.Scaled k 0 := ⟨0, W.hull_zero, (smul_zero k).symm⟩

theorem atom (ha : a ∈ W.atoms) : W.Scaled 1 a := ⟨a, mem_hull ha, (one_smul ℝ _).symm⟩

theorem neg (h : W.Scaled k a) : W.Scaled k (-a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨-x, hull_neg hx, (smul_neg _ _).symm⟩

theorem restrict (h : W.Scaled k a) (l u : ℕ) : W.Scaled k (cut l u a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨cut l u x, hull_cut hx _ _, cut_smul ..⟩

theorem dilate_mem (h : W.Scaled k a) {p : ℕ} (hp : 0 < p) : W.Scaled k (dilate p a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨dilate p x, hull_dilate hx hp, rfl⟩

theorem scale (h : W.Scaled k a) (t : ℝ) : W.Scaled (t*k) (t • a) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨x, hx, smul_smul ..⟩

theorem add (ha : W.Scaled k a) (hb : W.Scaled l b) (hk : 0 ≤ k) (hl : 0 ≤ l) :
    W.Scaled (k+l) (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  by_cases hz : k + l = 0
  · have hk₀ : k = 0 := by linarith
    have hl₀ : l = 0 := by linarith
    rw [hk₀,hl₀,zero_smul,zero_smul,add_zero,add_zero]
    exact zero _ _
  have hp : 0 < k+l := lt_of_le_of_ne (add_nonneg hk hl) (Ne.symm hz)
  have hmix : k / (k+l) + l / (k+l) = 1 := by rw [← add_div, div_self hz]
  refine ⟨(k / (k+l)) • x + (l / (k+l)) • y,
    convex_closedConvexHull hx hy (div_nonneg hk hp.le) (div_nonneg hl hp.le) hmix, ?_⟩
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hz, mul_div_cancel₀ _ hz]

theorem mono (ha : W.Scaled k a) (hk : 0 ≤ k) (hle : k ≤ l) : W.Scaled l a := by
  simpa only [add_zero, add_sub_cancel] using
    ha.add (zero W (l-k)) hk (sub_nonneg.mpr hle)

theorem bound (ha : W.Scaled k a) (hk : 0 ≤ k) (n : ℕ) : ‖a n‖ ≤ k := by
  obtain ⟨x,hx,rfl⟩ := ha
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hk]
  exact mul_le_of_le_one_right hk (hull_bound hx n)

end Scaled
end Waves
end Chowla.Levels

