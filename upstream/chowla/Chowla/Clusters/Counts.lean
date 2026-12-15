module

public import Chowla.Clusters.Witness

/-! # First and second movement counts

We charge the first failure to its two output positions and its second
transport label. The first transport label is then forced. A second
failure is charged to the first failure of its two subsidiary rows.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Chowla.Clusters.Frame

variable {α : Type*} [Fintype α] [DecidableEq α] (F : Frame α)
variable {C : ℝ} {r : ℕ}

private def key₁ (z : Arc α × Row α) : α × Pt α × ℕ :=
  (z.1.2.1,(z.2.2.1,z.2.2.2),z.1.2.2.2)

private def keys₁ (C : ℝ) (r : ℕ) :=
  (univ : Finset α).biUnion fun y =>
    {y} ×ˢ F.window (6*C) (F.loc (y,r)) ×ˢ F.P

private lemma card_keys₁ (C : ℝ) (r : ℕ) :
    (F.keys₁ C r).card ≤ Fintype.card α * (width (6*C) * F.P.card * F.P.card) := by
  rw [← card_univ]
  apply card_biUnion_le_card_mul
  intro y _
  rw [card_product, card_singleton, one_mul, card_product]
  exact Nat.mul_le_mul_right _ (F.card_window _ _)

private lemma key₁_mem (hr : r ∈ F.P) (z : Arc α × Row α)
    (hz : z ∈ F.incidence C (F.first C r)) : key₁ z ∈ F.keys₁ C r := by
  rcases z with ⟨⟨x,y,p,q⟩,x',y',s⟩
  rw [mem_incidence, mem_allowed, mem_first] at hz
  obtain ⟨⟨hp,hq,-⟩, hS, hbad⟩ := hz
  have hloc := F.corner_loc (F.failed_corner hp hq hr hS hbad)
  rw [abs_sub_comm] at hloc
  exact mem_biUnion.mpr ⟨y, mem_univ _, mem_product.mpr
    ⟨mem_singleton_self _, mem_product.mpr ⟨F.mem_window.mpr ⟨hS,hloc⟩,hq⟩⟩⟩

private lemma fibre₁ (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : α × Pt α × ℕ) :
    ((F.incidence C (F.first C r)).filter fun z => key₁ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨y,⟨y',s⟩,q⟩
  let S := (F.incidence C (F.first C r)).filter fun z => key₁ z = (y,(y',s),q)
  rcases S.eq_empty_or_nonempty with he | ⟨⟨⟨x₀,y₀,p,q₀⟩,x₀',y₀',s₀⟩, hw⟩
  · change S.card ≤ _
    simp [he]
  simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hw
  obtain ⟨⟨⟨hp,hq,-⟩, hS, hbad⟩, ey, ⟨ey',es⟩, eq⟩ := hw
  subst y₀ y₀' s₀ q₀
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,y,p,q),(z.2.1,y',s)) ∧ F.D C (z.1.1,p) (y,q) ∧
      F.D C (z.2.1,p) (y',q) := by
    rcases z with ⟨⟨x₁,y₁,p₁,q₁⟩,x₂,y₂,s₂⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_first,key₁,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨hp₁,_,hxy⟩, _, hbad'⟩, ey, ⟨ey',es⟩, eq⟩ := hz
    subst y₁ y₂ s₂ q₁
    have ep := F.corner_unique hs hC (F.failed_corner hp₁ hq hr hS hbad')
      (F.failed_corner hp hq hr hS hbad) hbad.2.2.2
    subst p₁
    exact ⟨rfl,hxy,hbad'.2.1⟩
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.2.1) (F.loc (y,q))
    (fun _ => F.loc (y',q)) hp hp
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (hfix z hz).2.2.1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- First failure count, summed over all geometrically allowed arcs. -/
theorem count_first (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.first C r e).card) ≤
      width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₁) (F.key₁_mem hr)
    ((width C)^2) (fun k _ => F.fibre₁ hr hs hC k)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₁ C r)).trans
  exact le_of_eq (by ring)

private def key₂ (z : Arc α × Row α × Row α) : ℕ × Arc α × Row α :=
  (z.2.1.2.2,(z.2.1.1,z.2.1.2.1,z.1.2.2),z.2.2)

private def keys₂ (C : ℝ) :=
  F.P.biUnion fun s => {s} ×ˢ F.incidence C (F.first C s)

private lemma card_keys₂ (hs : F.Small C) (hC : 0 ≤ C) :
    (F.keys₂ C).card ≤ F.P.card *
      (width (6*C) * (width C)^2 * Fintype.card α * F.P.card^2) := by
  apply card_biUnion_le_card_mul
  intro s hS
  rw [card_product, card_singleton, one_mul, card_incidence]
  exact F.count_first hS hs hC

private lemma key₂_mem (z : Arc α × Row α × Row α)
    (hz : z ∈ F.incidence C (F.second C r)) : key₂ z ∈ F.keys₂ C := by
  rcases z with ⟨⟨x,y,p,q⟩,⟨x₁,y₁,s₁⟩,x₂,y₂,s₂⟩
  rw [mem_incidence, mem_allowed, mem_second] at hz
  obtain ⟨⟨hp,hq,-⟩, hs₁, hs₂, -, hbad⟩ := hz
  refine mem_biUnion.mpr ⟨s₁,hs₁,mem_product.mpr ⟨mem_singleton_self _,?_⟩⟩
  exact F.mem_incidence.mpr ⟨F.mem_allowed.mpr ⟨hp,hq,hbad.1⟩, F.mem_first.mpr ⟨hs₂,hbad⟩⟩

private lemma fibre₂ (hr : r ∈ F.P) (k : ℕ × Arc α × Row α) (hk : k ∈ F.keys₂ C) :
    ((F.incidence C (F.second C r)).filter fun z => key₂ z = k).card ≤ (width C)^2 := by
  rcases k with ⟨s₁,⟨x₁,y₁,p,q⟩,x₂,y₂,s₂⟩
  obtain ⟨s, _, hk⟩ := mem_biUnion.mp hk
  have hq := (F.mem_allowed.mp (F.mem_incidence.mp (mem_product.mp hk).2).1).2.1
  let S := (F.incidence C (F.second C r)).filter fun z =>
    key₂ z = (s₁,(x₁,y₁,p,q),(x₂,y₂,s₂))
  have hfix (z) (hz : z ∈ S) :
      z = ((z.1.1,z.1.2.1,p,q),(x₁,y₁,s₁),(x₂,y₂,s₂)) ∧
      F.D C (z.1.1,r) (x₁,s₁) ∧ F.D C (z.1.1,p) (z.1.2.1,q) := by
    rcases z with ⟨⟨x,y,p',q'⟩,⟨a,b,s⟩,c,d,t⟩
    simp only [S,mem_filter,mem_incidence,mem_allowed,mem_second,key₂,Prod.mk.injEq] at hz
    obtain ⟨⟨⟨_,_,hxy⟩,_,_,ha,-⟩,es,⟨ea,eb,ep,eq⟩,ec,ed,et⟩ := hz
    subst s a b p' q' c d t
    exact ⟨rfl,ha,hxy⟩
  apply F.fibre_pair S (fun z => z.1.1) (fun z => z.1.2.1) (F.loc (x₁,s₁))
    (fun x => F.loc (x,p)) hr hq
  · exact fun z hz => (hfix z hz).2.1.1
  · exact fun z hz => (F.symm (hfix z hz).2.2).1
  · intro z hz w hw he he'
    apply (hfix z hz).1.trans
    rw [he, he']
    exact (hfix w hw).1.symm

/-- Second failure count, summed over all geometrically allowed arcs. -/
theorem count_second (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    (∑ e ∈ F.allowed C, (F.second C r e).card) ≤
      width (6*C) * (width C)^4 * Fintype.card α * F.P.card^3 := by
  rw [← card_incidence]
  apply (card_le_mul_card_image_of_maps_to (f := key₂) (F.key₂_mem (r := r))
    ((width C)^2) (F.fibre₂ hr)).trans
  apply (Nat.mul_le_mul_left _ (F.card_keys₂ hs hC)).trans
  exact le_of_eq (by ring)

def moveConst (C : ℝ) := width (6*C) * ((width C)^2 + (width C)^4)

/-- An arc meets the two movement thresholds k and Nk. -/
def Good (C : ℝ) (r k : ℕ) (e : Arc α) : Prop :=
  (F.first C r e).card ≤ k ∧ (F.second C r e).card ≤ F.P.card * k

def exceptional (C : ℝ) (r k : ℕ) :=
  (F.allowed C).filter fun e => ¬ F.Good C r k e

/-- For positive k the union of the exceptional sets has size at most
moveConst(C)|A|N²/k. -/
theorem exceptional_le (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) (k : ℕ) :
    (F.exceptional C r k).card * k ≤ moveConst C * Fintype.card α * F.P.card^2 := by
  have hN : 0 < F.P.card := card_pos.mpr ⟨r,hr⟩
  apply le_of_mul_le_mul_right _ hN
  let w (e : Arc α) := (F.first C r e).card * F.P.card + (F.second C r e).card
  calc
    _ = ∑ _ ∈ F.exceptional C r k, k * F.P.card := by rw [sum_const_nat (fun _ _ => rfl), mul_assoc]
    _ ≤ ∑ e ∈ F.exceptional C r k, w e := by
      apply sum_le_sum
      intro e he
      have hbad := (mem_filter.mp he).2
      by_cases h : (F.first C r e).card ≤ k
      · have h' : F.P.card * k ≤ (F.second C r e).card :=
          (lt_of_not_ge (fun h' => hbad ⟨h,h'⟩)).le
        rw [Nat.mul_comm]
        exact h'.trans (Nat.le_add_left _ _)
      exact (Nat.mul_le_mul_right _ (le_of_not_ge h)).trans (Nat.le_add_right _ _)
    _ ≤ ∑ e ∈ F.allowed C, w e :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = (∑ e ∈ F.allowed C, (F.first C r e).card) * F.P.card +
        (∑ e ∈ F.allowed C, (F.second C r e).card) := by
      simp only [w,sum_add_distrib,sum_mul]
    _ ≤ _ := by
      apply (Nat.add_le_add (Nat.mul_le_mul_right _ (F.count_first hr hs hC))
        (F.count_second hr hs hC)).trans
      exact le_of_eq (by unfold moveConst; ring)

end Chowla.Clusters.Frame
