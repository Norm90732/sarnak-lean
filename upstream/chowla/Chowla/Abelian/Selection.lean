module

public import Chowla.Abelian.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Retaining a common denominator on a balanced family of edges

Each label pair can have more than one certificate. Counting a cover
permits a symmetric choice of subgraph without any tie-breaking rule.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Chowla.Abelian
open Lift

variable {α : Type*} [Fintype α] {E : Edges α} {D : ℝ}

theorem exists_dense_part (hs : Balanced E) (hd : 1 ≤ D)
    (G : ℕ → α → α → ℕ → ℕ → Prop)
    (hflip : ∀ ⦃b i j p q⦄, G b i j p q → G b j i q p)
    (hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ D ∧ G b i j p q) :
    ∃ (b : ℕ) (F : Edges α), 0 < b ∧ (b:ℝ) ≤ D ∧ F ≤ E ∧ Balanced F ∧
      (∀ ⦃i j p q⦄, (p,q) ∈ F i j → G b i j p q) ∧
      countEdges E univ univ ≤ D * countEdges F univ univ := by
  let S := Icc 1 ⌊D⌋₊
  let F (b : ℕ) : Edges α := fun i j => (E i j).filter fun t => G b i j t.1 t.2
  have hn : S.Nonempty := ⟨1,mem_Icc.mpr ⟨le_rfl,Nat.le_floor (by simpa using hd)⟩⟩
  have hu : (S.card:ℝ) ≤ D := by
    simpa [S] using Nat.floor_le (zero_le_one.trans hd)
  have hcard (i j : α) : (E i j).card ≤ ∑ b ∈ S, (F b i j).card := by
    refine le_trans (card_le_card ?_) (card_biUnion_le (s := S) (t := fun b => F b i j))
    rintro ⟨p,q⟩ he
    obtain ⟨b,hb,hb',hg⟩ := hc he
    exact mem_biUnion.mpr ⟨b,mem_Icc.mpr ⟨hb,Nat.le_floor hb'⟩,mem_filter.mpr ⟨he,hg⟩⟩
  have hsum : countEdges E univ univ ≤ ∑ b ∈ S, countEdges (F b) univ univ := by
    unfold countEdges
    rw [← Nat.cast_sum]
    apply Nat.cast_le.mpr
    rw [sum_comm (s := S)]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm (s := S)]
    exact sum_le_sum fun j _ => hcard i j
  obtain ⟨b,hb,hm⟩ := exists_max_image S (fun b => countEdges (F b) univ univ) hn
  obtain ⟨hb₁,hb₂⟩ := mem_Icc.mp hb
  refine ⟨b,F b,hb₁,(Nat.cast_le.mpr hb₂).trans (Nat.floor_le (zero_le_one.trans hd)),
    fun _ _ => filter_subset ..,?_,fun _ _ _ _ h => (mem_filter.mp h).2,?_⟩
  · intro i j p q he
    obtain ⟨ht,hg⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hs ht,hflip hg⟩
  calc
    _ ≤ ∑ _t ∈ S, countEdges (F b) univ univ :=
      hsum.trans (sum_le_sum fun t ht => hm t ht)
    _ = (S.card:ℝ) * countEdges (F b) univ univ := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)

lemma keep_density {K : ℕ} {Q Y B : ℝ} {x : α → ℝ} {U : Finset ℕ}
    {F : Edges α} (hs : Positions E x U Y Q) (hB : 2 ≤ B)
    (hd : (1/B)*Y*(U.card:ℝ)^2 ≤ countEdges E univ univ)
    (hf : countEdges E univ univ ≤ B^K * countEdges F univ univ) :
    (1/B^(K+2)) * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ := by
  have hb : 0 < B := by linarith
  have hcard : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hs.card_bound univ
  have hc : (Fintype.card α:ℝ) ≤ B*Y := hcard.trans (mul_le_mul_of_nonneg_right hB hs.ypos.le)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < B^K)
  calc
    _ ≤ B^K * (1/B^(K+2) * (B*Y) * (U.card:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _)) (by positivity)
    _ = 1/B*Y*(U.card:ℝ)^2 := by rw [pow_add];field_simp
    _ ≤ _ := hd.trans hf

/-- The graph hypotheses consumed by the polynomial comparison theorem.
The same quantity R bounds the denominator and the approximation error,
and gives an inverse density bound. -/
def Certified (P : α → ℝ[X]) (k h : ℕ) (z : α → ℕ) (U : Finset ℕ)
    (Y Q R : ℝ) : Prop :=
  ∃ (F : Edges α) (b : ℕ),
    Positions F (fun i => MarkedGraph.position h (z i)) U Y Q ∧ Balanced F ∧
    1/R * Fintype.card α * (U.card:ℝ)^2 ≤ countEdges F univ univ ∧
    0 < b ∧ (b:ℝ) ≤ R ∧
    Poly.Compatible F (fun i => MarkedGraph.position h (z i)) P k b Q (100*h) R

/-- The power loss is uniform over all label sets and vertex systems. -/
theorem common (k : ℕ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ {α : Type*} [Fintype α] {X h : ℕ}
      {Q B : ℝ} {U : Finset ℕ} {E : Edges α} {P : α → ℝ[X]}
      {z : α → ℕ} {f : α → ℕ → ℂ},
      MarkedGraph.Scale X h Q → 2 ≤ B → B^K ≤ MarkedGraph.width h Q →
      MarkedGraph.Graph E z f U X h Q (1/B) →
      (∀ i, Test k h (z i) B (P i) (f i)) →
      Certified P k h z U (MarkedGraph.height X h) Q (B^K) := by
  obtain ⟨K,hK,he⟩ := edge_estimate k
  refine ⟨K+2,by omega,?_⟩
  intro α _ X h Q B U E P z f a hB hR g ht
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hw : B^K ≤ B^(K+2) := pow_le_pow_right₀ hb' (by omega)
  let G := fun b => Edge k h b Q (B^K) P z
  have hc : ∀ ⦃i j p q⦄, (p,q) ∈ E i j → ∃ b : ℕ, 0 < b ∧ (b:ℝ) ≤ B^K ∧
      G b i j p q := by
    intro i j p q hij
    obtain ⟨hp,hq⟩ := g.positions.labels hij
    have hl := g.large hij
    rw [one_div,← div_eq_inv_mul,div_le_iff₀' hb] at hl
    exact he (P := P) (z := z) (f := f) (ht i) (ht j) hB a.hpos a.qpos
      (g.positions.band p hp).1 (g.positions.band q hq).1 (hw.trans hR) hl
  obtain ⟨b,F,hb₁,hb₂,hF,hbal,hgood,hd⟩ :=
    exists_dense_part g.balanced (one_le_pow₀ hb') G (fun _ _ _ _ _ e => Edge.symm e) hc
  refine ⟨F,b,g.positions.sub hF,hbal,keep_density g.positions hB g.dense hd,
    hb₁,hb₂.trans hw,?_⟩
  intro i j p q hij
  obtain ⟨m,hm,_,hall⟩ := hgood hij
  exact ⟨m,hm,fun s hs hs' => (hall s hs hs').mono
    (mul_le_mul_of_nonneg_right hw (by have := a.qpos; positivity))⟩

end Chowla.Abelian

