module

public import Chowla.Paths.Layers
public import Chowla.Paths.Prune

/-! # Cumulative pruning without loss at each stage

Keep two kernels. T is the fixed original kernel and G has undergone only
external deletions. The vertices in R were removed by pruning. A deleted
vertex is charged against a loss in its row or against its neighbours in R.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε d b E : ℝ} {T G G' : α → α → ℝ}
  {R R' : Finset α}

/-- Every removed vertex had a sufficient deficit when it was removed.
This invariant is monotone as further edges and vertices are removed. -/
def Charged (w d : ℝ) (T G : α → α → ℝ) (R : Finset α) : Prop :=
  ∀ x ∈ R, d / 2 ≤ deg w T x R + (deg w T x univ - deg w G x univ)

theorem Charged.mono (hc : Charged w d T G R) (hw : 0 ≤ w)
    (hgg : ∀ x y, G' x y ≤ G x y) : Charged w d T G' R := by
  intro x hx
  have hh : deg w G' x univ ≤ deg w G x univ := avg_le hw fun y _ => hgg x y
  linarith [hc x hx]

theorem Charged.prefix (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E) :
    d / 2 * mass w R ≤ E + C * mass w R ^ 2 + ε * mass w R := by
  have h₁ := avg_le ht.hw (s := R) (f := fun _ => d / 2)
    (g := fun x => deg w T x R + (deg w T x univ - deg w G x univ)) hc
  rw [avg_const, avg_add, avg_sub] at h₁
  have h₂ : edges w T R univ - edges w G R univ ≤ E := by
    refine le_trans ?_ he
    unfold edges
    rw [← avg_sub, ← avg_sub]
    exact avg_mono ht.hw (subset_univ R) fun x _ =>
      sub_nonneg.mpr (show deg w G x univ ≤ deg w T x univ from avg_le ht.hw fun y _ => hle x y)
  have h₃ := hcomp.square ht.hw R
  unfold edges at h₂ h₃
  linarith

/-- Inequalities guaranteeing that a single vertex cannot cross the
excluded interval of the pruning estimate. E is a cumulative budget. -/
structure Budget (w C ε d b E : ℝ) : Prop where
  dpos : 0 < d
  bpos : 0 ≤ b
  atom : w ≤ b
  width : 8 * C * b ≤ d
  noise : 8 * ε ≤ d
  cap : 8 * E ≤ d * b

theorem Budget.tight {E' : ℝ} (h : Budget w C ε d b E) (he : E' ≤ E) :
    Budget w C ε d b E' := { h with cap := by linarith [h.cap] }

theorem Budget.small (h : Budget w C ε d b E) (hC : 1 ≤ C) : 8 * b ≤ d := by
  linarith [h.width, mul_le_mul_of_nonneg_right hC h.bpos]

theorem Charged.small (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ 2 * b) :
    d * mass w R ≤ 8 * E ∧ mass w R ≤ b := by
  have h₁ := hc.prefix ht hcomp hle he
  have h₂ : 4 * C * mass w R ≤ d := by
    linarith [mul_le_mul_of_nonneg_left hR hcomp.nonneg, hb.width]
  have hm := mass_nonneg ht.hw R
  have h₃ : d * mass w R ≤ 8 * E := by
    linarith [mul_le_mul_of_nonneg_right h₂ hm, mul_le_mul_of_nonneg_right hb.noise hm]
  exact ⟨h₃, le_of_mul_le_mul_left (h₃.trans hb.cap) hb.dpos⟩

/-- Grow the charged set as far as possible within budget. At the remaining
vertices the loss in the entire row, including pruning, is at most d/2. -/
theorem Charged.close (hc : Charged w d T G R) (ht : Bounds w T)
    (hcomp : Majorant w C ε T) (hle : ∀ x y, G x y ≤ T x y)
    (he : edges w T univ univ - edges w G univ univ ≤ E)
    (hb : Budget w C ε d b E) (hR : mass w R ≤ b) :
    ∃ S : Finset α, R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b ∧ d * mass w S ≤ 8 * E ∧
      ∀ x ∉ S, deg w T x S + (deg w T x univ - deg w G x univ) ≤ d / 2 := by
  classical
  let candidates := (univ : Finset α).powerset.filter
    fun S => R ⊆ S ∧ Charged w d T G S ∧ mass w S ≤ b
  have hr : R ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ R), Subset.refl _, hc, hR⟩
  obtain ⟨S,hS,hmax⟩ := candidates.exists_max_image card ⟨R,hr⟩
  obtain ⟨hrs,hcs,hs⟩ := (mem_filter.mp hS).2
  have hsmall := (hcs.small ht hcomp hle he hb (by linarith [hb.bpos])).1
  refine ⟨S,hrs,hcs,hs,hsmall,?_⟩
  intro x hx
  by_contra! hf
  have hnew : Charged w d T G (insert x S) := by
    intro y hy
    have hy' : d / 2 ≤ deg w T y S + (deg w T y univ - deg w G y univ) := by
      rcases mem_insert.mp hy with hxy | hy'
      · exact hxy.symm ▸ hf.le
      · exact hcs y hy'
    exact hy'.trans (add_le_add (ht.deg_mono y (subset_insert _ _)) le_rfl)
  have hnext : mass w (insert x S) ≤ 2 * b := by
    rw [mass_insert hx]; linarith [hb.atom]
  have hcap := (hnew.small ht hcomp hle he hb hnext).2
  have hyes : insert x S ∈ candidates :=
    mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hrs.trans (subset_insert _ _), hnew, hcap⟩
  have hbad := hmax _ hyes
  rw [card_insert_of_notMem hx] at hbad
  exact (Nat.not_succ_le_self _) hbad

variable [DecidableEq α]

def survivors (G : α → α → ℝ) (R : Finset α) := cut G (univ \ R)

theorem Bounds.survivors (h : Bounds w G) (R : Finset α) :
    Bounds w (survivors G R) := h.cut _

theorem survivor_edges_loss (hg : Bounds w G) (R : Finset α) :
    edges w G univ univ - edges w (survivors G R) univ univ ≤ 2 * mass w R := by
  unfold survivors
  rw [edges_cut_univ]
  have he (s : Finset α) :
      edges w G (univ \ R) s + edges w G R s = edges w G univ s :=
    avg_sdiff (subset_univ R) w (fun x => deg w G x s)
  linarith [he univ, he (univ \ R), edges_swap hg.symm w (univ \ R) univ,
    hg.edges_mass R univ, hg.edges_mass R (univ \ R)]

theorem survivor_degree (ht : Bounds w T) (hg : Bounds w G)
    (hle : ∀ x y, G x y ≤ T x y) {x : α} (hx : x ∉ R)
    (hc : deg w T x R + (deg w T x univ - deg w G x univ) ≤ d / 2)
    (s : Finset α) : deg w T x s - deg w (survivors G R) x s ≤ d / 2 := by
  have hle' : ∀ x y, survivors G R x y ≤ T x y :=
    fun a b => (cut_le hg _ a b).trans (hle _ _)
  refine (deg_loss ht.hw hle' x s).trans ?_
  rw [survivors, deg_cut_univ (mem_sdiff.mpr ⟨mem_univ x,hx⟩)]
  have hh : deg w G x (univ \ R) + deg w G x R = deg w G x univ :=
    avg_sdiff (subset_univ R) w (G x)
  have hR : deg w G x R ≤ deg w T x R := avg_le ht.hw fun y _ => hle x y
  linarith

theorem deg_survivors_sdiff {x : α} (G : α → α → ℝ) (R s : Finset α) :
    deg w (survivors G R) x (s \ R) = deg w (survivors G R) x s := by
  unfold deg avg
  congr 1
  apply sum_subset sdiff_subset
  intro y hy hy'
  have hR : y ∈ R := Classical.byContradiction fun hn => hy' (mem_sdiff.mpr ⟨hy,hn⟩)
  simp [survivors, cut, hR]

end Chowla.Paths
