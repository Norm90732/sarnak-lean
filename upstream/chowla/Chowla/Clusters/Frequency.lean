module

public import Chowla.Clusters.Reach

/-! # Exact compatibility of the lifted frequencies

A matched pair of clusters supplies a second label for each edge.
Coprimality then preserves the sharp original coefficient 1/10 while
raising the scale by the d-th power of the marked prime.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C σ θ : ℝ}
variable {p q r s : ℕ} {E Ew : Edges α} {x y : α}

/-- Lifted frame, with unchanged positions, labels and degree. -/
def lifted (r : ℕ) (hr : r ∈ F.P) (β : α → ℝ) : Frame α :=
  { F with H := (r : ℝ)^F.d * F.H, φ := β, hH := mul_pos (pow_pos (F.label_pos hr) _) F.hH }

lemma edge_zoom {b c ε : ℝ} (h : F.D (1/10) (x,p) (y,q))
    (hx : Near ((s : ℝ)^F.d * b - F.φ x) ε)
    (hy : Near ((s : ℝ)^F.d * c - F.φ y) ε) :
    Near ((s : ℝ)^F.d * ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c))
      ((q : ℝ)^F.d * ε + (p : ℝ)^F.d * ε + (1/10)/F.H) := by
  have he := ((hx.pow_mul q F.d).sub (hy.pow_mul p F.d)).add h.2
  convert he using 1
  dsimp only
  ring

/-- Use an exact root at the marked label and an approximate root at a
second label, with no loss in the marked error after division. -/
lemma edge_compat {x' y' : α} {b c : ℝ} (he : F.Respects E)
    (hC : 1/10 ≤ C) (hs : F.Small C) (hr : r ∈ F.P) (hs' : s ∈ F.P) (hne : r ≠ s)
    (hxy : (p,q) ∈ E x y) (hxy' : (p,q) ∈ E x' y')
    (hx : Near ((r : ℝ)^F.d * b - F.φ x) 0)
    (hy : Near ((r : ℝ)^F.d * c - F.φ y) 0)
    (hx' : Near ((s : ℝ)^F.d * b - F.φ x') (C / (F.H * F.Q^F.d)))
    (hy' : Near ((s : ℝ)^F.d * c - F.φ y') (C / (F.H * F.Q^F.d))) :
    Near ((q : ℝ)^F.d * b - (p : ℝ)^F.d * c) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hbase := F.edge_zoom (he hxy).2.2 hx hy
  rw [mul_zero,mul_zero,zero_add,zero_add] at hbase
  have hother := F.edge_zoom (he hxy').2.2 hx' hy'
  have h₁ : (1/10)/F.H ≤ F.scale * (C/F.H) :=
    (div_le_div_of_nonneg_right hC F.hH.le).trans
      (le_mul_of_one_le_left (div_nonneg (by linarith) F.hH.le) F.scale_ge)
  have h₂ (t : ℕ) (ht : t ∈ F.P) :
      (t : ℝ)^F.d * (C / (F.H * F.Q^F.d)) ≤ F.scale * (C/F.H) := by
    have hε : 0 ≤ C/F.H := div_nonneg (by linarith) F.hH.le
    rw [div_mul_eq_div_div]
    apply mul_le_mul (F.power_le ht) (div_le_self hε (one_le_pow₀ F.hQ))
      (div_nonneg hε (pow_pos F.Qpos _).le) (zero_le_one.trans F.scale_ge)
  have h₃ : 0 ≤ F.scale * (C/F.H) := hbase.nonneg.trans h₁
  have h₄ : (1/10)/F.H ≤ F.err C := by unfold err; linarith
  have h₅ := add_le_add (add_le_add (h₂ q (he hxy).2.1) (h₂ p (he hxy).1)) h₁
  have h₆ := F.unzoom hr hs' hne hs h₄
    (h₅.trans (le_of_eq (by unfold err; ring))) hbase hother
  convert h₆ using 1
  rw [mul_comm ((r : ℝ)^F.d) F.H, div_mul_eq_div_div, div_mul_eq_div_div]

/-- The chosen lift serves all final clusters through the point. -/
def Serves (C σ θ : ℝ) (r : ℕ) (x : α) (b : ℝ) : Prop :=
  ∀ T : Finset (Pt α), F.Cluster (F.radii C 11) T →
    F.size σ θ 4 7 ≤ (T.card : ℝ) → (x,r) ∈ T →
    ∀ v ∈ T, Near ((v.2 : ℝ)^F.d * b - F.φ v.1)
      (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d))

lemma matched_other (h : F.Ready C σ θ)
    (hm : F.Matched E r p q x y (F.radii C 11) (F.size σ θ 4 7))
    {b c : ℝ} (hb : F.Serves C σ θ r x b) (hc : F.Serves C σ θ r y c) :
    ∃ s ∈ F.P, r ≠ s ∧ ∃ x' y', (p,q) ∈ E x' y' ∧
      Near ((s : ℝ)^F.d * b - F.φ x') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) ∧
      Near ((s : ℝ)^F.d * c - F.φ y') (F.grow (F.outer (F.radii C 11)) / (F.H * F.Q^F.d)) := by
  obtain ⟨A,B,hA,hB,hx,hy,ha,hb',hpre⟩ := hm
  have hsize := F.threshold_le.mpr ((h.large le_rfl le_rfl).trans hb')
  obtain ⟨u,hu,-,v,hv,-,hne⟩ := strong_iff.mp (F.strong_self hB h.width_threshold hsize)
  have hother : ∃ w ∈ B, r ≠ w.2 := by
    by_cases he : r = u.2
    · exact ⟨v,hv,he ▸ hne⟩
    exact ⟨u,hu,he⟩
  obtain ⟨w,hw,hr⟩ := hother
  obtain ⟨x',hx',he⟩ := hpre w hw
  exact ⟨w.2,hB.1 w hw,hr,x',w.1,he,hb A hA ha hx _ hx',hc B hB hb' hy w hw⟩

variable [Fintype α] [DecidableEq α] {V W : Finset α}

/-- Frequency comparison on the reached subgraph. Outside W we may choose
any exact root, so the first identity holds at every vertex. -/
theorem frequency_lift (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      ∀ ⦃x y p q⦄, x ∈ W → y ∈ W → (p,q) ∈ Ew x y →
        Near ((q : ℝ)^F.d * β x - (p : ℝ)^F.d * β y) (1 / (10 * ((r : ℝ)^F.d * F.H))) := by
  have hchoose (x : α) : ∃ b : ℝ, Near ((r : ℝ)^F.d * b - F.φ x) 0 ∧
      (x ∈ W → F.Serves C σ θ r x b) := by
    by_cases hx : x ∈ W
    · obtain ⟨b,hb,ht⟩ := F.root_last h (hreg _ hx) (hreach _ hx)
      exact ⟨b,hb,fun _ => ht⟩
    · refine ⟨F.φ x / (r : ℝ)^F.d, Near.of_eq 0 ?_, fun h' => (hx h').elim⟩
      rw [mul_div_cancel₀ _ (pow_pos (F.label_pos hr) _).ne', sub_self, Int.cast_zero]
  let β x := Classical.choose (hchoose x)
  have hβ (x) : Near ((r : ℝ)^F.d * β x - F.φ x) 0 ∧ (x ∈ W → F.Serves C σ θ r x (β x)) :=
    Classical.choose_spec (hchoose x)
  refine ⟨β,fun x => (hβ x).1,?_⟩
  intro x y p q hx hy hxy
  have hm := F.matched_last h he hg (hw hx) (hw hy) hxy (hreach x hx)
  obtain ⟨s,hs,hne,x',y',hxy',hx',hy'⟩ :=
    F.matched_other h hm ((hβ x).2 hx) ((hβ y).2 hy)
  have h₁ := h.radius 11
  have h₂ := h₁.trans (F.le_outer (by linarith))
  have h₃ := h₂.trans (F.le_grow (by linarith))
  have hxy₀ := (hg.choose_spec.2 (hw hx) (hw hy) hxy).1
  exact F.edge_compat he h₃ h.hsmall hr hs hne hxy₀ hxy' (hβ x).1 (hβ y).1 hx' hy'

/-- Any subgraph of the weak graph supported on the reached set admits
the next frame with its original positions and sharp edge bound. -/
theorem respects_lift {E' : Edges α} (h : F.Ready C σ θ) (he : F.Respects E)
    (hr : r ∈ F.P) (hg : F.Gate E Ew V r F.weak (F.radii C 10)) (hw : W ⊆ V)
    (hreg : ∀ x ∈ W, F.Regular (F.radii C 11) F.threshold (x,r))
    (hreach : ∀ x ∈ W, F.reached r (F.radii C 10) (F.size σ θ 4 6) x)
    (hsub : ∀ ⦃x y p q⦄, (p,q) ∈ E' x y → x ∈ W ∧ y ∈ W ∧ (p,q) ∈ Ew x y) :
    ∃ β : α → ℝ, (∀ x, Near ((r : ℝ)^F.d * β x - F.φ x) 0) ∧
      (F.lifted r hr β).Respects E' := by
  obtain ⟨β,hβ,hphase⟩ := F.frequency_lift h he hr hg hw hreg hreach
  refine ⟨β,hβ,?_⟩
  intro x y p q hxy
  obtain ⟨hx,hy,hxy'⟩ := hsub hxy
  obtain ⟨hp,hq,hpos,-⟩ := he (hg.choose_spec.2 (hw hx) (hw hy) hxy').1
  refine ⟨hp,hq,hpos,?_⟩
  have ha := hphase hx hy hxy'
  rw [div_mul_eq_div_div] at ha
  exact ha

end Chowla.Clusters.Frame
