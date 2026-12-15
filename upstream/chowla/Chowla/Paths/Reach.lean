module

public import Chowla.Paths.Columns
public import Chowla.Paths.Loss

/-! # From a dense relation to four-step paths

A rectangular lower bound for the two-step kernel suffices.
All losses and the dependence on the size of the two test subsets are explicit.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w : ℝ} {T D : α → α → ℝ}
  {A U S R : Finset α} {κ σ v h η β : ℝ}

/-- The lower bound holding simultaneously for all large subsets of U. -/
def PathBound (w : ℝ) (T : α → α → ℝ) (U : Finset α) (σ β : ℝ) : Prop :=
  ∀ S ⊆ U, ∀ R ⊆ U, σ ≤ mass w S → σ ≤ mass w R → β ≤ quad w T S R

/-- Atomwise lower bounds on T² are unnecessary. This uniform family of
cut inequalities is the only comparison used to choose the good set. -/
def Detects (w : ℝ) (T D : α → α → ℝ) (h η : ℝ) : Prop :=
  ∀ s t, h * edges w D s t ≤ edges w (two w T) s t + η

theorem common_cut (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (S R Z : Finset α) [DecidableEq α] :
    edges w (two w D) S R ≤ 2 * (edges w D Z S + edges w D (univ \ Z) R) := by
  rw [common_mass hd]
  let p := fun z => deg w D z S * deg w D z R
  rw [← avg_sdiff (subset_univ Z) w p, add_comm, mul_add]
  apply add_le_add
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact (mul_le_mul_of_nonneg_left
      ((hd.deg_mass hw z R).trans ((mass_mono hw (subset_univ R)).trans hm))
      (hd.deg_nn hw z S)).trans_eq (mul_comm _ _)
  · unfold edges
    rw [← mul_avg]
    apply avg_le hw
    intro z _
    exact mul_le_mul_of_nonneg_right
      ((hd.deg_mass hw z S).trans ((mass_mono hw (subset_univ S)).trans hm))
      (hd.deg_nn hw z R)

theorem small_bad_common (hd : Relation D A) (hw : 0 ≤ w) (hs : 0 < σ) (hv : 0 ≤ v)
    (hb : edges w (bad w D v) U U ≤ σ ^ 2 / 2) (hSU : S ⊆ U) (hRU : R ⊆ U)
    (hS : σ ≤ mass w S) (hR : σ ≤ mass w R) :
    v * σ ^ 2 / 2 ≤ edges w (two w D) S R := by
  have hst := mul_le_mul hS hR hs.le (mass_nonneg hw S)
  have hbad := (bad_mass_le (D := D) hw v hSU hRU).trans hb
  refine le_trans ?_ (good_pairs hd hw v S R)
  have h0 : σ ^ 2 / 2 ≤ mass w S * mass w R - edges w (bad w D v) S R := by
    linarith
  linarith [mul_le_mul_of_nonneg_right h0 hv]

theorem lower_min (hd : Relation D A) (hw : 0 ≤ w)
    (hm : mass w (univ : Finset α) ≤ 2) (ht : Detects w T D h η)
    (hh : 0 ≤ h) (he : 16 * η ≤ h * v * σ ^ 2)
    (hc : v * σ ^ 2 / 2 ≤ edges w (two w D) S R) :
    h * v * σ ^ 2 / 8 ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R)) := by
  classical
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  let Z := univ.filter fun z => f z ≤ g z
  have hZ : avg w Z (fun z => min (f z) (g z)) = edges w (two w T) Z S :=
    avg_congr fun z hz => min_eq_left (mem_filter.mp hz).2
  have hY : avg w (univ \ Z) (fun z => min (f z) (g z)) =
      edges w (two w T) (univ \ Z) R := by
    apply avg_congr
    intro z hz
    have hn : ¬ f z ≤ g z := fun hle =>
      (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _, hle⟩)
    exact min_eq_right (le_of_not_ge hn)
  have hp := hc.trans (common_cut hd hw hm S R Z)
  change _ ≤ avg w univ (fun z => min (f z) (g z))
  rw [← avg_sdiff (subset_univ Z), hZ, hY]
  linarith [mul_le_mul_of_nonneg_left hp hh, ht Z S, ht (univ \ Z) R]

theorem quad_of_min (hw : Bounds w T) (hm : mass w (univ : Finset α) ≤ 2)
    {b : ℝ} (hb : 0 ≤ b) (hmin : b ≤ avg w univ (fun z =>
      min (deg w (two w T) z S) (deg w (two w T) z R))) :
    b ^ 2 / 2 ≤ quad w T S R := by
  let f := fun z => deg w (two w T) z S
  let g := fun z => deg w (two w T) z R
  have hle : avg w univ (fun z => min (f z) (g z) ^ 2) ≤ quad w T S R := by
    apply avg_le hw.hw
    intro z _
    have hnn : 0 ≤ min (f z) (g z) :=
      le_min (hw.two.deg_nn z S) (hw.two.deg_nn z R)
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hnn (hw.two.deg_nn z S)
  have h1 := pow_le_pow_left₀ hb hmin 2
  have h2 := h1.trans (avg_sq_le w univ (fun z => min (f z) (g z)))
  have h3 := mul_le_mul hm hle (avg_nonneg hw.hw fun _ _ => sq_nonneg _) (by norm_num)
  linarith [h2.trans h3]

/-- Dense bounded relation implies a uniform four-step lower bound on a large set.
The vertex subset can be chosen inside a prescribed set of high-degree vertices. -/
theorem four_step_of_detects (hw : Bounds w T)
    (hm : mass w (univ : Finset α) ≤ 2) (hd : Relation D A)
    (ht : Detects w T D h η) (hdense : 4 * κ ≤ edges w D univ univ)
    (hk : 0 < κ) (hs : 0 < σ) (hv : 0 ≤ v) (hh : 0 ≤ h)
    (hvs : 100 * v ≤ κ * σ ^ 2) (he : 16 * η ≤ h * v * σ ^ 2) :
    ∃ U ⊆ A, κ ≤ mass w U ∧ PathBound w T U σ ((h * v * σ ^ 2 / 8) ^ 2 / 2) := by
  obtain ⟨U, hU, hu, hb⟩ := choose_col hd hw.hw hm hk hs hv hvs hdense
  refine ⟨U, hU, hu, ?_⟩
  intro S hS R hR hsm hrm
  have hc := small_bad_common hd hw.hw hs hv hb hS hR hsm hrm
  exact quad_of_min hw hm (by positivity) (lower_min hd hw.hw hm ht hh he hc)

/-- The four-step property survives a further thinning of the edge kernel. -/
theorem PathBound.thin (hp : PathBound w T U σ β) {T' : α → α → ℝ}
    (hT : Bounds w T) (hT' : Bounds w T') (hle : ∀ x y, T' x y ≤ T x y)
    {U' : Finset α} (hu : U' ⊆ U)
    {β' : ℝ} (hb : β' + 4 * (edges w T univ univ - edges w T' univ univ) ≤ β) :
    PathBound w T' U' σ β' := by
  intro s hs t ht hs' ht'
  linarith [hp s (hs.trans hu) t (ht.trans hu) hs' ht', quad_loss hT hT' hle s t]

end Chowla.Paths
