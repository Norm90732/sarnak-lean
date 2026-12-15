module

public import Chowla.Levels.Abel
public import Chowla.Levels.Application

/-! # Sliding sums give harmonic bounds for aligned tests

For an active aligned block use all starts in the preceding block.
These sets of starts are disjoint. The whole tested block lies in every
one of the corresponding sliding intervals of length 3H.
-/

@[expose] public section
noncomputable section
open scoped ComplexConjugate

namespace Chowla.Levels.Harmonic

/-- The integer points of a half-open real interval. -/
def points (x y : ℝ) : Finset ℕ := Finset.Ico ⌈x⌉₊ ⌈y⌉₊

theorem mem_points {x y : ℝ} {n : ℕ} :
    n ∈ points x y ↔ x ≤ (n:ℝ) ∧ (n:ℝ) < y := by
  simp [points, Nat.ceil_le, Nat.lt_ceil]

namespace Sliding

/-- An envelope on unweighted sums against individual waves. -/
def Envelope (W : Waves) (f : Word) (u h : ℕ) (M : ℝ) : Prop :=
  ∀ x ∈ W.atoms, ∀ l r : ℕ, u ≤ l+1 → r < u+h →
    ‖corr f x (Finset.Ioc l r)‖ ≤ M

/-- A uniform sliding estimate on the dyadic intervals meeting the support.
The common nonnegative envelope M may be the local supremum. -/
def Estimate (W : Waves) (f : Word) (Y : ℝ) (h : ℕ) (ε : ℝ) : Prop :=
  ∃ M : ℕ → ℝ, (∀ u, 0 ≤ M u) ∧
    (∀ u ∈ points (Y/16) (8*Y), Envelope W f u h (M u)) ∧
    ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε

theorem dyadic {M : ℕ → ℝ} {x ε : ℝ} (hx : 0 ≤ x) (he : 0 ≤ ε) (m : ℕ)
    (h : ∀ t : ℝ, x ≤ t → 2*t ≤ 2^m*x → ∑ u ∈ points t (2*t), M u ≤ t*ε) :
    ∑ u ∈ points x (2^m*x), M u ≤ 2^m*x*ε := by
  induction m with
  | zero => simp [points,mul_nonneg hx he]
  | succ m ih =>
    have h₁ : x ≤ 2^m*x := le_mul_of_one_le_left hx (one_le_pow₀ (by norm_num))
    have h₂ : 2^(m+1)*x = 2*(2^m*x) := by ring
    have h₃ : 2^m*x ≤ 2^(m+1)*x := by rw [h₂]; linarith
    have hb := ih fun t ht ht' => h t ht (ht'.trans h₃)
    have hc := h (2^m*x) h₁ h₂.ge
    have hu : points x (2^(m+1)*x) =
        points x (2^m*x) ∪ points (2^m*x) (2*(2^m*x)) := by
      ext n
      rw [h₂, Finset.mem_union, mem_points, mem_points, mem_points]
      constructor
      · intro hn
        by_cases hlt : (n:ℝ) < 2^m*x
        · exact Or.inl ⟨hn.1,hlt⟩
        · exact Or.inr ⟨le_of_not_gt hlt,hn.2⟩
      · rintro (hn | hn)
        · exact ⟨hn.1,hn.2.trans_le (h₃.trans_eq h₂)⟩
        · exact ⟨h₁.trans hn.1,hn.2⟩
    have hd : Disjoint (points x (2^m*x)) (points (2^m*x) (2*(2^m*x))) := by
      exact Finset.disjoint_left.mpr fun _ h₄ h₅ =>
        (mem_points.mp h₄).2.not_ge (mem_points.mp h₅).1
    rw [hu, Finset.sum_union hd, h₂]
    linarith

/-- Seven dyadic intervals cover [Y/16,8Y). -/
theorem cover {M : ℕ → ℝ} {Y ε : ℝ} {h : ℕ} (hY : 0 < Y) (he : 0 ≤ ε)
    (hdy : ∀ X : ℝ, Y/16 ≤ X → X ≤ 4*Y →
      ∑ u ∈ points X (2*X), M u ≤ X * h * ε) :
    ∑ u ∈ points (Y/16) (8*Y), M u ≤ 8*Y*h*ε := by
  have h₁ : (2:ℝ)^7 * (Y/16) = 8*Y := by ring
  rw [← h₁, mul_assoc]
  apply dyadic (by positivity) (by positivity)
  intro t ht ht'
  rw [h₁] at ht'
  rw [← mul_assoc]
  exact hdy t ht (by linarith)

/-- The i-th aligned block, numbered from zero. -/
def cell (H i : ℕ) : Finset ℕ := Finset.Ioc (i*H) ((i+1)*H)

theorem cell_card (H i : ℕ) : (cell H i).card = H := by
  simp [cell, Nat.add_mul]

theorem cell_disjoint (H : ℕ) {i j : ℕ} (h : i ≠ j) :
    Disjoint (cell H i) (cell H j) := by
  apply Finset.disjoint_left.mpr
  intro n hi hj
  obtain ⟨hi,hi'⟩ := Finset.mem_Ioc.mp hi
  obtain ⟨hj,hj'⟩ := Finset.mem_Ioc.mp hj
  rcases lt_or_gt_of_ne h with h|h
  · exact hj.not_ge (hi'.trans (Nat.mul_le_mul_right H h))
  · exact hi.not_ge (hj'.trans (Nat.mul_le_mul_right H h))

theorem cells (H : ℕ) (s : Finset ℕ) (k : ℕ) :
    Set.PairwiseDisjoint (↑s) (fun i => cell H (i+k)) := by
  intro i _ j _ hij
  exact cell_disjoint H (by omega)

theorem previous {n H : ℕ} (hH : 0 < H) (hn : H < n) :
    n ∈ cell H ((n-1)/H - 1 + 1) := by
  have hdiv : 1 ≤ (n-1)/H := (Nat.le_div_iff_mul_le hH).mpr (by omega)
  rw [Nat.sub_add_cancel hdiv, cell, Finset.mem_Ioc, Nat.add_mul, one_mul]
  constructor
  · have := Nat.div_mul_le_self (n-1) H
    omega
  · have : n-1 < (n-1)/H*H + H := Nat.lt_div_mul_add hH
    omega

theorem inside {n u H i : ℕ} {Y : ℝ} (hY : 32*(H:ℝ) ≤ Y)
    (hn : n ∈ cell H (i+1)) (hn' : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8)
    (hu : u ∈ cell H i) : u ∈ points (Y/16) (8*Y) := by
  obtain ⟨hn,hn''⟩ := Finset.mem_Ioc.mp hn
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have h₁ : u < n := hu'.trans_lt hn
  have h₂ : n < u + 2 * H := by
    simp only [Nat.add_mul, one_mul] at hn''
    omega
  have h₃ : (u:ℝ) < n := by exact_mod_cast h₁
  have h₄ : (n:ℝ) < u + 2 * (H:ℝ) := by exact_mod_cast h₂
  rw [mem_points]
  constructor <;> linarith [hn'.1, hn'.2]

theorem on_cell {W : Waves} {f a : Word} {H i u : ℕ} {k M : ℝ}
    (ha : W.Aligned H k a) (hu : u ∈ cell H i)
    (hb : Envelope W f u (3*H) M) :
    ‖∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)‖ ≤
      (↑((i+1)*H+1):ℝ)⁻¹ * (k * M) := by
  change ‖∑ n ∈ Finset.Ioc ((i+1)*H) ((i+1+1)*H), (f n * conj (a n)) / (n:ℂ)‖ ≤ _
  apply harmonic_sum_le (f := fun n => f n * conj (a n)) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  intro j _ hj'
  change j ≤ (i+1+1)*H at hj'
  obtain ⟨hu,hu'⟩ := Finset.mem_Ioc.mp hu
  have hi : j < u+3*H := by
    simp only [Nat.add_mul, one_mul] at hj'
    omega
  have he : ∑ n ∈ Finset.Ioc ((i+1)*H) j, f n * conj (a n) =
      corr f (cut ((i+1)*H) ((i+1+1)*H) a) (Finset.Ioc ((i+1)*H) j) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hl,hr⟩ := Finset.mem_Ioc.mp hn
    simp only [cut, ite_eq_left (And.intro hl (hr.trans hj'))]
  rw [he]
  exact (ha.read (i+1)).corr_le ha.nonneg fun x hx => hb x hx _ _ (by omega) hi



/-- The averaged bound does not require comparing any individual sliding
maximum with a pointwise envelope on unrelated intervals. -/
theorem Estimate.aligned {W : Waves} {f a : Word} {H : ℕ} {Y ε r k : ℝ}
    (h : Estimate W f Y (3*H) ε) (hH : 0 < H) (hY : 32*(H:ℝ) ≤ Y) (he : 0 ≤ ε)
    (ha : W.Aligned H k a) (hr : r ≤ 3) (hs : InWindow Y r a) :
    ‖ip f a‖ ≤ 384*k*ε := by
  classical
  obtain ⟨M,hm,hb,hdy⟩ := h
  have hy : 0 < Y := lt_of_lt_of_le (by positivity) hY
  have hwin (n : ℕ) (hn : a n ≠ 0) : Y ≤ (n:ℝ)*8 ∧ (n:ℝ) ≤ Y*8 := by
    have ht := hs.mono hy hr n hn
    norm_num at ht
    exact ht
  have hlt (n : ℕ) (hn : a n ≠ 0) : H < n := by
    have h₁ : (H:ℝ) < n := by
      have hp : 0 < (H:ℝ) := by positivity
      linarith [(hwin n hn).1]
    exact_mod_cast h₁
  let T := (show (Function.support a).Finite from hs.finite).toFinset
  have ht (n : ℕ) : n ∈ T ↔ a n ≠ 0 := by simp [T]
  let s := T.image fun n => (n-1)/H - 1
  have hins {i u : ℕ} (hi : i ∈ s) (hu : u ∈ cell H i) :
      u ∈ points (Y/16) (8*Y) := by
    obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hi
    have hn' := (ht n).mp hn
    exact inside hY (previous hH (hlt n hn')) (hwin n hn') hu
  let b (i : ℕ) := ∑ n ∈ cell H (i+1), f n * conj (a n) / (n:ℂ)
  have hip : ip f a = ∑ i ∈ s, b i := by
    unfold b
    rw [← Finset.sum_biUnion (cells H s 1)]
    refine tsum_eq_sum fun n hn => ?_
    have hz : a n = 0 := by
      by_contra hne
      exact hn (Finset.mem_biUnion.mpr ⟨(n-1)/H - 1,
        Finset.mem_image_of_mem _ ((ht n).mpr hne), previous hH (hlt n hne)⟩)
    simp [hz]
  have hcell (i : ℕ) (hi : i ∈ s) :
      (H:ℝ) * ‖b i‖ ≤ ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
    have heq : (H:ℝ) * ‖b i‖ = ∑ _ ∈ cell H i, ‖b i‖ := by
      rw [Finset.sum_const, cell_card, nsmul_eq_mul]
    rw [heq]
    refine Finset.sum_le_sum fun u hu => ?_
    have hs' := hins hi hu
    have hlow := (mem_points.mp hs').1
    have hup : (u:ℝ) ≤ (↑((i+1)*H+1):ℝ) := by
      exact_mod_cast (Finset.mem_Ioc.mp hu).2.trans (Nat.le_succ _)
    have hinv : (↑((i+1)*H+1):ℝ)⁻¹ ≤ (Y/16)⁻¹ := by
      simpa only [one_div] using
        one_div_le_one_div_of_le (by positivity : 0 < Y/16) (hlow.trans hup)
    rw [mul_assoc]
    exact (on_cell ha hu (hb u hs')).trans
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg ha.nonneg (hm u)))
  have hsub : s.biUnion (cell H) ⊆ points (Y/16) (8*Y) := by
    intro u hu
    obtain ⟨i,hi,hu⟩ := Finset.mem_biUnion.mp hu
    exact hins hi hu
  have hpair : Set.PairwiseDisjoint (↑s) (cell H) := cells H s 0
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (H:ℝ))
  have hk := ha.nonneg
  calc
    _ ≤ (H:ℝ) * ∑ i ∈ s, ‖b i‖ := by
      rw [hip]
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ ∑ i ∈ s, ∑ u ∈ cell H i, (Y/16)⁻¹ * k * M u := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcell
    _ = (Y/16)⁻¹ * k * ∑ u ∈ s.biUnion (cell H), M u := by
      rw [← Finset.sum_biUnion hpair, Finset.mul_sum]
    _ ≤ (Y/16)⁻¹ * k * (8*Y*(↑(3*H):ℝ)*ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => hm u)).trans
        (cover hy he hdy)
    _ = _ := by
      push_cast
      field_simp
      ring

end Sliding
end Chowla.Levels.Harmonic
