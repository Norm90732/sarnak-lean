module

public import Chowla.Vertical.Torus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Common torus frequency on weighted subintervals -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3 OAI.Erdos3.CircleFourier
open scoped NNReal BigOperators
namespace Chowla.Vertical

variable {X ι Ω V J : Type*} [Fintype J]

/-- Uniform approximation of a test only costs its error times the
total mass. Individual weights may be arbitrarily large. -/
theorem weighted_component (S : Finset Ω) (w u : Ω → ℂ) (v : J → Ω → ℂ)
    {δ B M : ℝ} (hδ : 0 < δ) (hB : 0 < B) (hM : 0 < M)
    (hm : (Fintype.card J : ℝ) ≤ M) (hw : ∑ i ∈ S, ‖w i‖ ≤ B)
    (he : ∀ i ∈ S, ‖(∑ j, v j i) - u i‖ ≤ δ/2)
    (hc : δ*B ≤ ‖∑ i ∈ S, w i * u i‖) :
    ∃ j, δ*B/(2*M) ≤ ‖∑ i ∈ S, w i * v j i‖ := by
  let r := fun j => ∑ i ∈ S, w i * v j i
  have he' : ‖(∑ j, r j) - ∑ i ∈ S, w i * u i‖ ≤ B * (δ/2) := by
    unfold r
    rw [sum_comm, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ δ/2))
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [← mul_sum, ← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he i hi) (norm_nonneg _)
  have hr : δ*B/2 ≤ ∑ j, ‖r j‖ := by
    have h := norm_le_norm_add_norm_sub (∑ j, r j) (∑ i ∈ S, w i * u i)
    linarith only [h,hc,he',norm_sum_le univ r]
  have hn : (univ : Finset J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hr
    exact (not_lt_of_ge hr) (by positivity)
  have hsmall : (∑ _j : J, δ*B/(2*M)) ≤ δ*B/2 := by
    rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ δ*B/(2*M))).trans_eq ?_
    field_simp
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le hn (hsmall.trans hr)
  exact ⟨j,hj⟩

theorem large_colour [Fintype V] [Nonempty V] (c : V → J) {M : ℝ}
    (hm : (Fintype.card J:ℝ) ≤ M) :
    ∃ (j : J) (W : Finset V), W.Nonempty ∧ (Fintype.card V:ℝ) ≤ M * W.card ∧
      ∀ t ∈ W, c t = j := by
  classical
  have hJ : Nonempty J := Nonempty.map c inferInstance
  let w := fun j => univ.filter (fun t => c t = j)
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun j => (w j).card) univ_nonempty
  have hs : Fintype.card V ≤ Fintype.card J * (w j).card := calc
    Fintype.card V = ∑ t : V, (1:ℕ) := by simp
    _ = ∑ i : J, ∑ _ ∈ w i, (1:ℕ) :=
      (sum_fiberwise_of_maps_to (fun v _ => mem_univ (c v)) _).symm
    _ ≤ ∑ _i : J, (w j).card := sum_le_sum fun i hi => by simpa using hj i hi
    _ = _ := by simp
  have hn : (w j).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, mul_zero] at hs
    exact Fintype.card_pos.not_ge hs
  refine ⟨j,w j,hn,?_,fun t ht => (mem_filter.mp ht).2⟩
  have hreal : (Fintype.card V:ℝ) ≤ (Fintype.card J:ℝ) * (w j).card := by exact_mod_cast hs
  exact hreal.trans (mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg _))

variable [Fintype ι] [PseudoMetricSpace X] [Fintype V] [Nonempty V]

def count (d : ℕ) (O δ : ℝ) := (height d O (δ/2))^(2*d)

/-- Each vertex can carry its own weighted interval, orbit and
observable. Both extraction costs are explicit, independent of the
number of vertices and of the number of points on an interval. -/
theorem common_frequency (A : ι → IsometricCircleAction X)
    (hc : ∀ i j, (A i).Commutes (A j)) {D : ℝ≥0}
    (hd : ∀ i t x, dist ((A i).act t x) x ≤ D * ‖t‖)
    (L : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (B : V → ℝ) (hB : ∀ v, 0 < B v)
    (S : V → Finset Ω) (w : V → Ω → ℂ) (x : V → Ω → X)
    (F : V → X → ℂ) (hl : ∀ v, LipschitzWith L (F v)) (hb : ∀ v y, ‖F v y‖ ≤ 1)
    (hw : ∀ v, ∑ i ∈ S v, ‖w v i‖ ≤ B v)
    (hu : ∀ v, δ*B v ≤ ‖∑ i ∈ S v, w v i * F v (x v i)‖) :
    ∃ (ν : ι → ℤ) (W : Finset V) (G : V → X → ℂ),
      W.Nonempty ∧ (Fintype.card V:ℝ) ≤ count (Fintype.card ι) (L * (D:ℝ)) δ * W.card ∧
      (∀ i, |(ν i : ℝ)| ≤ height (Fintype.card ι) (L * (D:ℝ)) (δ/2)) ∧
      (∀ v, LipschitzWith L (G v) ∧ ∀ y, ‖G v y‖ ≤ 1) ∧
      (∀ v i (t : Angle) y, G v ((A i).act t y) = character (ν i • t) * G v y) ∧
      (∀ v (g : X → X) (z : ℂ), (∀ i t y, (A i).act t (g y) = g ((A i).act t y)) →
        (∀ y, F v (g y) = z * F v y) → ∀ y, G v (g y) = z * G v y) ∧
      ∀ v ∈ W, δ*B v/(2*count (Fintype.card ι) (L * (D:ℝ)) δ) ≤
        ‖∑ i ∈ S v, w v i * G v (x v i)‖ := by
  obtain ⟨J,inst,ν,U,hcard,hfreq,hU⟩ := torus A hc hd L (show 0 < δ/2 by positivity)
  let R := count (Fintype.card ι) (L * (D:ℝ)) δ
  have hR : 0 < R := pow_pos (height_pos _ (mul_nonneg L.coe_nonneg D.coe_nonneg)
    (by positivity : 0 < δ/2)) _
  have hgood (v : V) := hU (F v) (hl v) (hb v)
  have pick (v : V) : ∃ j : J, δ*B v/(2*R) ≤
      ‖∑ i ∈ S v, w v i * U j (F v) (x v i)‖ :=
    weighted_component (S v) (w v) (fun i => F v (x v i))
      (fun j i => U j (F v) (x v i)) hδ (hB v) hR hcard (hw v)
      (fun i _ => (hgood v).2.2.2 (x v i)) (hu v)
  choose c hchoose using pick
  obtain ⟨j,W,hn,hm,hconst⟩ := large_colour c hcard
  exact ⟨ν j, W, fun v => U j (F v), hn,hm,hfreq j,fun v => (hgood v).1 j,
    fun v => (hgood v).2.1 j, fun v g z hg hz => (hgood v).2.2.1 g z hg hz j,
    fun v hv => hconst v hv ▸ hchoose v⟩

end Chowla.Vertical
