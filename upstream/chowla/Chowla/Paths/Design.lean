module

public import Chowla.Paths.History

/-! # A layered subgraph stable under arbitrary cumulative deletions -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε t d b E σ β : ℝ} {T G : α → α → ℝ}
  {U W R : Finset α} {V : ℕ → Finset α}

/-- An interface for the next lift. V 0 is the union of two designated sets,
one of which has many length-four paths. New vertices in each of the next
four layers have substantial degree into the preceding layer. -/
structure Design (w : ℝ) (T : α → α → ℝ) (U W : Finset α) (V : ℕ → Finset α)
    (t d σ β : ℝ) : Prop where
  bounds : Bounds w T
  dpos : 0 < d
  small : d ≤ t
  start : V 0 = U ∪ W
  nested : Monotone V
  support : ∀ x y, 0 < T x y → x ∈ V 4 ∧ y ∈ V 4
  left : t ≤ mass w U
  right : t ≤ mass w W
  toRight : ∀ x ∈ U, t ≤ deg w T x W
  toLeft : ∀ x ∈ W, t ≤ deg w T x U
  new : ∀ i < 4, ∀ x ∈ (V (i+1) \ V i), d ≤ deg w T x (V i)
  paths : PathBound w T U σ β

theorem Design.minimum (h : Design w T U W V t d σ β) {x : α} (hx : x ∈ V 4) :
    d ≤ deg w T x (V 4) := by
  have hdeg (i : ℕ) (hi : i ≤ 4) (hy : x ∈ V i) : d ≤ deg w T x (V 4) := by
    induction i with
    | zero =>
      rw [h.start] at hy
      have hsub : U ∪ W ⊆ V 4 := by rw [← h.start]; exact h.nested (Nat.zero_le _)
      rcases mem_union.mp hy with hu | hw
      · exact h.small.trans ((h.toRight x hu).trans
          (h.bounds.deg_mono x (subset_union_right.trans hsub)))
      · exact h.small.trans ((h.toLeft x hw).trans
          (h.bounds.deg_mono x (subset_union_left.trans hsub)))
    | succ i ih =>
      by_cases hprev : x ∈ V i
      · exact ih (Nat.le_of_succ_le hi) hprev
      · exact (h.new i hi x (mem_sdiff.mpr ⟨hy, hprev⟩)).trans
          (h.bounds.deg_mono x (h.nested (Nat.le_of_succ_le hi)))
  exact hdeg 4 le_rfl hx

theorem Design.edge_mass (h : Design w T U W V t d σ β) :
    t ^ 2 ≤ edges w T univ univ := by
  have hm := min_degree_mass h.bounds h.toRight
  rw [sq]
  exact ((mul_le_mul_of_nonneg_left h.left (h.dpos.le.trans h.small)).trans hm).trans
    (h.bounds.edges_mono (subset_univ _) (subset_univ _))

/-- Take the induced graph on the fourth layer. -/
theorem build_design (ht : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    (hd : 0 < d) (hdt : d ≤ t) (hdb : 32 * d ≤ β)
    (hu : t ≤ mass w U) (hw : t ≤ mass w W)
    (hud : ∀ x ∈ U, t ≤ deg w T x W) (hwd : ∀ x ∈ W, t ≤ deg w T x U)
    (hp : PathBound w T U σ β) :
    Design w (cut T (layer w T d (U ∪ W) 4)) U W (layer w T d (U ∪ W))
      t d σ (3 * β / 4) := by
  let L := layer w T d (U ∪ W)
  have hL : Monotone L := layer_mono _ _ _ _
  have hU : U ⊆ L 4 := subset_union_left.trans (layer_init _ _ _ _ _)
  have hW : W ⊆ L 4 := subset_union_right.trans (layer_init _ _ _ _ _)
  refine ⟨ht.cut _, hd, hdt, rfl, hL, ?_, hu, hw, ?_, ?_, ?_,
    hp.layers ht hm hd.le hdb subset_union_left⟩
  · intro x y hxy
    unfold cut at hxy
    split at hxy
    · assumption
    · exact False.elim ((lt_irrefl _) hxy)
  · intro x hx
    rw [deg_cut (hU hx) hW]; exact hud x hx
  · intro x hx
    rw [deg_cut (hW hx) hU]; exact hwd x hx
  · intro i hi x hx
    have hx' : x ∈ L 4 := hL hi (mem_sdiff.mp hx).1
    rw [deg_cut hx' (hL (Nat.le_of_succ_le hi))]
    exact layer_new hx

omit [Fintype α] in
theorem mass_removed (w : ℝ) (hw : 0 ≤ w) (U R : Finset α) :
    mass w U - mass w R ≤ mass w (U \ R) := by
  have hs := mass_sdiff (inter_subset_left (s₁ := U) (s₂ := R)) w
  have hi : U \ (U ∩ R) = U \ R := by
    ext x
    simp only [mem_sdiff, mem_inter]
    constructor
    · exact fun h => ⟨h.1, fun hy => h.2 ⟨h.1,hy⟩⟩
    · exact fun h => ⟨h.1, fun hy => h.2 hy.2⟩
  rw [hi] at hs
  linarith [mass_mono hw (show U ∩ R ⊆ R from inter_subset_right)]

theorem State.supp (h : State w d b E T G R) {x y : α} (hp : 0 < G x y) :
    x ∉ R ∧ y ∉ R := by
  obtain ⟨H,_,_,_,_,_,hg⟩ := h.witness
  rw [hg, survivors, cut] at hp
  split at hp
  · rename_i he
    exact ⟨(mem_sdiff.mp he.1).2,(mem_sdiff.mp he.2).2⟩
  · exact False.elim ((lt_irrefl _) hp)

/-- All original designated degree conditions persist on the surviving sets.
There is just one path-loss estimate against the original graph. -/
theorem Design.survive (h : Design w T U W V t d σ (3 * β / 4)) (st : State w d b E T G R)
    (hb : 2 * b ≤ t) (he : 16 * (E + 2 * b) ≤ β) :
    Design w G (U \ R) (W \ R) (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) := by
  refine ⟨st.bounds, by linarith [h.dpos], by linarith [h.small], ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, st.paths h.bounds h.paths (by linarith)⟩
  · rw [h.start, union_sdiff_distrib]
  · intro i j hij x hx
    exact mem_sdiff.mpr ⟨h.nested hij (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩
  · intro x y hxy
    have hs := h.support x y (hxy.trans_le (st.le x y))
    have hr := st.supp hxy
    exact ⟨mem_sdiff.mpr ⟨hs.1,hr.1⟩, mem_sdiff.mpr ⟨hs.2,hr.2⟩⟩
  · linarith [mass_removed w h.bounds.hw U R, h.left, st.small]
  · linarith [mass_removed w h.bounds.hw W R, h.right, st.small]
  · intro x hx
    obtain ⟨hU,hx'⟩ := mem_sdiff.mp hx
    linarith [h.toRight x hU, st.degree h.bounds hx' W, h.small]
  · intro x hx
    obtain ⟨hW,hx'⟩ := mem_sdiff.mp hx
    linarith [h.toLeft x hW, st.degree h.bounds hx' U, h.small]
  · intro i hi x hx
    obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hV,hx'⟩ := mem_sdiff.mp hmem
    have hnn : x ∉ V i := fun hx'' => hn (mem_sdiff.mpr ⟨hx'',hx'⟩)
    linarith [h.new i hi x (mem_sdiff.mpr ⟨hV,hnn⟩), st.degree h.bounds hx' (V i)]

end Chowla.Paths
