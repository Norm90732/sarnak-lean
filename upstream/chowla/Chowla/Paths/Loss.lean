module

public import Chowla.Paths.Kernel

/-! # Stability of the four-step mass under edge deletion -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T T' : α → α → ℝ}
  {s t : Finset α}

theorem two_le (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) (x y : α) :
    two w T' x y ≤ two w T x y :=
  avg_le h.hw fun z _ => mul_le_mul (hle x z) (hle y z) (h'.nonneg y z) (h.nonneg x z)

theorem deg_loss (hw : 0 ≤ w) (hle : ∀ x y, T' x y ≤ T x y)
    (x : α) (s : Finset α) :
    deg w T x s - deg w T' x s ≤ deg w T x univ - deg w T' x univ := by
  unfold deg
  rw [← avg_sub, ← avg_sub]
  exact avg_mono hw (subset_univ s) fun y _ => sub_nonneg.mpr (hle x y)

theorem edges_two (h : Bounds w T) :
    edges w (two w T) univ univ =
      avg w univ (fun x => deg w T x univ * deg w T x univ) := by
  unfold edges
  simp_rw [deg_two h]
  exact step_sum h (fun x => deg w T x univ)

private theorem prod_loss {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b' ≤ b) (ha1 : a' ≤ 1)
    (hb1 : b ≤ 1) : a * b - a' * b' ≤ (a - a') + (b - b') := by
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb1),
    mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ha1)]

theorem edges_two_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y) :
    edges w (two w T) univ univ - edges w (two w T') univ univ ≤
      2 * (edges w T univ univ - edges w T' univ univ) := by
  rw [edges_two h, edges_two h']
  unfold edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd : deg w T' x univ ≤ deg w T x univ := avg_le h.hw fun y _ => hle x y
  exact prod_loss hd hd (h'.row x) (h.row x)

/-- Removing a directed mass of edges changes the four-step mass
between any two subsets by at most four times that mass. -/
theorem quad_loss (h : Bounds w T) (h' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    (s t : Finset α) :
    quad w T s t - quad w T' s t ≤
      4 * (edges w T univ univ - edges w T' univ univ) := by
  have h2 := two_le h h' hle
  refine le_trans (b := 2 * (edges w (two w T) univ univ - edges w (two w T') univ univ)) ?_
    (by linarith [edges_two_loss h h' hle])
  unfold quad edges
  rw [← avg_sub, ← avg_sub, two_mul, ← avg_add]
  apply avg_le h.hw
  intro x _
  have hd (u : Finset α) : deg w (two w T') x u ≤ deg w (two w T) x u :=
    avg_le h.hw fun y _ => h2 x y
  exact (prod_loss (hd s) (hd t) (h'.two.deg_le x s) (h.two.deg_le x t)).trans
    (add_le_add (deg_loss h.hw h2 x s) (deg_loss h.hw h2 x t))

theorem pos_two (h : Bounds w T) {x y : α} (hp : 0 < two w T x y) :
    ∃ z, 0 < T x z ∧ 0 < T z y := by
  obtain ⟨z, _, hz⟩ := avg_exists_pos h.hw hp
  exact ⟨z, pos_of_mul_pos_left hz (h.nonneg y z), (h.symm y z) ▸
    pos_of_mul_pos_right hz (h.nonneg x z)⟩

/-- A positive four-step mass contains a walk, allowing repeated vertices. -/
theorem exists_path (h : Bounds w T) (hp : 0 < quad w T s t) :
    ∃ a ∈ s, ∃ b c d e, e ∈ t ∧ 0 < T a b ∧ 0 < T b c ∧ 0 < T c d ∧ 0 < T d e := by
  obtain ⟨c, _, hc⟩ := avg_exists_pos h.hw hp
  obtain ⟨a, ha, hac⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_left hc (h.two.deg_nn c t))
  obtain ⟨e, he, hce⟩ := avg_exists_pos h.hw
    (pos_of_mul_pos_right hc (h.two.deg_nn c s))
  rw [two_symm] at hac
  obtain ⟨b, hab, hbc⟩ := pos_two h hac
  obtain ⟨d, hcd, hde⟩ := pos_two h hce
  exact ⟨a, ha, b, c, d, e, he, hab, hbc, hcd, hde⟩

end Chowla.Paths
