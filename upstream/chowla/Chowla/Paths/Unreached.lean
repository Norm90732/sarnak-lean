module

public import Chowla.Paths.Reaches
public import Chowla.Paths.Cross

/-! # Counting vertices left outside the strong and weak walks -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Paths

variable {α : Type*}
  {S A B : Finset α} {Ts Tw T : α → α → ℝ} {n : ℕ} {x y : α}

/-- Four strong steps followed by at most n weak steps. -/
def Arrives (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (x : α) : Prop :=
  ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} n x

def missing (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) : Finset α :=
  A.filter fun x => ¬ Arrives Ts Tw S n x

theorem mem_missing :
    x ∈ missing Ts Tw S n A ↔ x ∈ A ∧ ¬ Arrives Ts Tw S n x := mem_filter

theorem missing_subset (Ts Tw : α → α → ℝ) (S : Finset α) (n : ℕ) (A : Finset α) :
    missing Ts Tw S n A ⊆ A := filter_subset _ _

theorem Arrives.more (h : Arrives Ts Tw S n x) : Arrives Ts Tw S (n+1) x := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.more⟩

theorem Arrives.step (h : Arrives Ts Tw S n x) (he : 0 < Tw x y) :
    Arrives Ts Tw S (n+1) y := by
  obtain ⟨z,hz,hx⟩ := h
  exact ⟨z,hz,hx.step he⟩

theorem Arrives.strong (Tw : α → α → ℝ) (h : Reaches Ts S 4 x) :
    Arrives Ts Tw S 0 x :=
  ⟨x,h,Reaches.start _ (mem_singleton_self _)⟩

variable [Fintype α] {w e t σ β : ℝ}

/-- The strong phase of propagation. -/
theorem missing_strong (h : Bounds w T) (hs : Bounds w Ts) (hle : ∀ x y, Ts x y ≤ T x y)
    (hp : PathBound w T A σ β)
    (hloss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hS : S ⊆ A) (hSm : σ ≤ mass w S) (Tw : α → α → ℝ) :
    mass w (missing Ts Tw S 0 A) < σ := by
  by_contra! hm
  let R := missing Ts Tw S 0 A
  have hq : 0 < quad w Ts S R := by
    linarith [hp S hS R (missing_subset _ _ _ _ _) hSm hm, quad_loss h hs hle S R]
  obtain ⟨a,ha,b,c,d,x,hx,hab,hbc,hcd,hdx⟩ := exists_path hs hq
  exact (mem_missing.mp hx).2
    (Arrives.strong Tw (((((Reaches.start Ts ha).step hab).step hbc).step hcd).step hdx))

theorem no_edges_arrived (hw : Bounds w Tw) (hx : x ∈ missing Ts Tw S (n+1) B)
    (A : Finset α) : deg w Tw x A = deg w Tw x (missing Ts Tw S n A) := by
  unfold deg missing
  rw [avg_filter]
  apply avg_congr
  intro y _
  split
  · rfl
  · rename_i h
    have ha := Classical.byContradiction h
    refine le_antisymm (le_of_not_gt ?_) (hw.nonneg _ _)
    intro he
    exact (mem_missing.mp hx).2 (ha.step (he.trans_eq (hw.symm x y)))

/-- At the next step every unavailable edge either has already been
deleted, or points to a vertex missed at the previous step. -/
theorem missing_edges (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) B) ≤
      e + edges w T (missing Ts Tw S (n+1) B) (missing Ts Tw S n A) := by
  let R := missing Ts Tw S (n+1) B
  let P := missing Ts Tw S n A
  have h1 (x : α) (hx : x ∈ R) :
      t ≤ (deg w T x univ - deg w Tw x univ) + deg w T x P := by
    have hd' := hd x (mem_missing.mp hx).1
    have hh : deg w Tw x P ≤ deg w T x P := avg_le h.hw fun y _ => hle x y
    have he : deg w Tw x A = deg w Tw x P := no_edges_arrived hw hx A
    linarith [deg_loss h.hw hle x A]
  have h2 := avg_le h.hw (s := R) (f := fun _ => t)
    (g := fun x => (deg w T x univ - deg w Tw x univ) + deg w T x P) h1
  rw [avg_const, avg_add, mul_comm] at h2
  refine h2.trans (add_le_add ?_ le_rfl)
  refine le_trans (avg_mono h.hw (subset_univ R) (fun x _ =>
    sub_nonneg.mpr (show deg w Tw x univ ≤ deg w T x univ from avg_le h.hw fun y _ => hle x y))) ?_
  rw [avg_sub]
  exact hloss

variable [DecidableEq α]

theorem missing_new (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (hd : ∀ x ∈ B \ A, t ≤ deg w T x A) (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    t * mass w (missing Ts Tw S (n+1) (B \ A)) ≤ e + mass w (missing Ts Tw S n A) := by
  refine (missing_edges h hw hle hloss hd Ts S n).trans (add_le_add le_rfl ?_)
  rw [edges_swap h.symm]
  exact h.edges_mass _ _

omit [Fintype α] in
theorem missing_union (hw : 0 ≤ w) (Ts Tw : α → α → ℝ) (S A B : Finset α) (n : ℕ) :
    mass w (missing Ts Tw S (n+1) B) ≤
      mass w (missing Ts Tw S n A) + mass w (missing Ts Tw S (n+1) (B \ A)) := by
  have hs : missing Ts Tw S (n+1) B ⊆
      missing Ts Tw S n A ∪ missing Ts Tw S (n+1) (B \ A) := by
    intro x hx
    obtain ⟨hb, hn⟩ := mem_missing.mp hx
    by_cases ha : x ∈ A
    · exact mem_union.mpr (.inl (mem_missing.mpr ⟨ha,fun h => hn h.more⟩))
    · exact mem_union.mpr (.inr (mem_missing.mpr ⟨mem_sdiff.mpr ⟨hb,ha⟩,hn⟩))
  refine (mass_mono hw hs).trans ?_
  unfold mass
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_union_le _ _) hw

theorem missing_step (h : Bounds w T) (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e) (he : 0 ≤ e)
    (ht : 0 < t) (ht' : t ≤ 1) (hd : ∀ x ∈ B \ A, t ≤ deg w T x A)
    (Ts : α → α → ℝ) (S : Finset α) (n : ℕ) :
    e + mass w (missing Ts Tw S (n+1) B) ≤ (e + mass w (missing Ts Tw S n A)) * (2 / t) := by
  rw [← mul_div_assoc, le_div_iff₀ ht]
  have h1 := mul_le_mul_of_nonneg_left (missing_union h.hw Ts Tw S A B n) ht.le
  have h2 := mul_le_of_le_one_right (add_nonneg he
    (mass_nonneg h.hw (missing Ts Tw S n A))) ht'
  linarith [missing_new h hw hle hloss hd Ts S n]

end Chowla.Paths
