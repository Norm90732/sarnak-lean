module

public import Chowla.Paths.Charge

/-! # Adaptive deletions with a cumulative budget

A state exposes the current surviving kernel G. The auxiliary kernel H
records only deletions made externally. It is a witness to the invariant,
so a new deletion may be chosen using only the actual remaining graph.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α]
  {w C ε d b E e : ℝ} {T G H U : α → α → ℝ} {R S : Finset α}

/-- Record the external deletion from G to U in H, leaving the previously
pruned rows and columns unchanged. -/
def recordLoss (H G U : α → α → ℝ) (x y : α) := H x y - (G x y - U x y)

omit [Fintype α] [DecidableEq α] in
theorem recordLoss_le (h : ∀ x y, U x y ≤ G x y) (H : α → α → ℝ) (x y : α) :
    recordLoss H G U x y ≤ H x y := sub_le_self _ (sub_nonneg.mpr (h x y))

omit [DecidableEq α] in
theorem recordLoss_bound (hh : Bounds w H) (hg : Bounds w G) (hu : Bounds w U)
    (hgh : ∀ x y, G x y ≤ H x y) (hug : ∀ x y, U x y ≤ G x y) :
    Bounds w (recordLoss H G U) where
  hw := hh.hw
  nonneg x y := sub_nonneg.mpr ((sub_le_self _ (hu.nonneg _ _)).trans (hgh _ _))
  symm x y := by rw [recordLoss, recordLoss, hh.symm x y, hg.symm x y, hu.symm x y]
  row x := (avg_le hh.hw (fun y _ => recordLoss_le hug H x y)).trans (hh.row x)

omit [DecidableEq α] in
theorem recordLoss_mass (w : ℝ) (H G U : α → α → ℝ) :
    edges w (recordLoss H G U) univ univ =
      edges w H univ univ - (edges w G univ univ - edges w U univ univ) := by
  unfold edges deg recordLoss
  simp only [avg_sub]

theorem recordLoss_survivors (hrs : R ⊆ S) (H U : α → α → ℝ) :
    survivors (recordLoss H (survivors H R) U) S = survivors U S := by
  funext x y
  unfold recordLoss survivors cut
  split
  · rename_i hs
    have hxr := mem_sdiff.mpr ⟨mem_univ x, fun hx => (mem_sdiff.mp hs.1).2 (hrs hx)⟩
    have hyr := mem_sdiff.mpr ⟨mem_univ y, fun hy => (mem_sdiff.mp hs.2).2 (hrs hy)⟩
    simp only [ite_eq_left (And.intro hxr hyr)]; ring
  · rfl

/-- A stable graph after at most E total mass of external edge deletions. -/
structure State (w d b E : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop where
  small : mass w R ≤ b
  sharp : d * mass w R ≤ 8 * E
  witness : ∃ H, Bounds w H ∧ (∀ x y, H x y ≤ T x y) ∧
    edges w T univ univ - edges w H univ univ ≤ E ∧ Charged w d T H R ∧
    (∀ x ∉ R, deg w T x R + (deg w T x univ - deg w H x univ) ≤ d / 2) ∧
    G = survivors H R

theorem State.initial (ht : Bounds w T) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    State w d b 0 T T ∅ := by
  refine ⟨by simpa [mass] using hb, by simp [mass], T, ht, fun _ _ => le_rfl, by simp, ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
  · intro x _
    simp [deg]; linarith
  · funext x y
    simp [survivors, cut]

theorem State.bounds (st : State w d b E T G R) : Bounds w G := by
  obtain ⟨H, hh, _, _, _, _, rfl⟩ := st.witness
  exact hh.survivors R

theorem State.le (st : State w d b E T G R) (x y : α) : G x y ≤ T x y := by
  obtain ⟨H, hh, hle, _, _, _, rfl⟩ := st.witness
  exact (cut_le hh _ x y).trans (hle x y)

theorem State.loss (st : State w d b E T G R) :
    edges w T univ univ - edges w G univ univ ≤ E + 2 * mass w R := by
  obtain ⟨H, hh, _, he, _, _, rfl⟩ := st.witness
  linarith [survivor_edges_loss hh R]

theorem State.degree (st : State w d b E T G R) (ht : Bounds w T)
    {x : α} (hx : x ∉ R) (s : Finset α) :
    deg w T x s - d / 2 ≤ deg w G x (s \ R) := by
  obtain ⟨H, hh, hle, _, _, hc, rfl⟩ := st.witness
  rw [deg_survivors_sdiff]
  linarith [survivor_degree ht hh hle hx (hc x hx) s]

theorem State.paths (st : State w d b E T G R) (ht : Bounds w T)
    {A : Finset α} {σ β β' : ℝ} (hp : PathBound w T A σ β)
    (hb : β' + 4 * (E + 2 * b) ≤ β) :
    PathBound w G (A \ R) σ β' :=
  hp.thin ht st.bounds st.le sdiff_subset (by linarith [st.loss, st.small])

/-- One arbitrary external deletion followed by pruning. The estimate is
charged against the fixed initial kernel at the new cumulative budget E+e. -/
theorem State.update (st : State w d b E T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hu : Bounds w U) (hug : ∀ x y, U x y ≤ G x y)
    (he : edges w G univ univ - edges w U univ univ ≤ e)
    (hb : Budget w C ε d b (E + e)) :
    ∃ S : Finset α, R ⊆ S ∧ State w d b (E + e) T (survivors U S) S := by
  obtain ⟨H, hh, hle, hmass, hc, _, hg⟩ := st.witness
  have hgh : ∀ x y, G x y ≤ H x y := by
    rw [hg]
    exact cut_le hh _
  let H' := recordLoss H G U
  have hh' : Bounds w H' := recordLoss_bound hh st.bounds hu hgh hug
  have hle' : ∀ x y, H' x y ≤ T x y :=
    fun x y => (recordLoss_le hug H x y).trans (hle x y)
  have hmass' : edges w T univ univ - edges w H' univ univ ≤ E + e := by
    unfold H'
    rw [recordLoss_mass]
    linarith
  have hc' : Charged w d T H' R := hc.mono ht.hw (recordLoss_le hug H)
  obtain ⟨S,hrs,hcs,hs,hsharp,hd⟩ := hc'.close ht hcomp hle' hmass' hb st.small
  refine ⟨S, hrs, hs, hsharp, H', hh', hle', hmass', hcs, hd, ?_⟩
  unfold H'
  rw [hg, recordLoss_survivors hrs]

end Chowla.Paths
