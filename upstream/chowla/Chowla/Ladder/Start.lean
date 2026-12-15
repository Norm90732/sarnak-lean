module

public import Chowla.Ladder.Insertion

/-! # From sliding intervals to the first aligned length

On each short aligned block only 2h sliding tests can contribute.
Multiplying their sum by n on [X,3X] costs at most 3X, by summing
tail restrictions. This inserts the harmonic weights exactly and uses
the single window I(2X,1), including both end blocks.
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Ladder
open Levels Levels.Harmonic

variable {X h H : ℕ} {W : Waves} {a f : Word} {A : ℕ → Word} {k c : ℝ}

/-- A test is zero away from its specified sliding interval. -/
def On (u h : ℕ) (a : Word) : Prop := ∀ n, a n ≠ 0 → u ≤ n ∧ n < u+h

/-- Witnesses for a large mean of local correlations. -/
structure SlidingTests (W : Waves) (X h : ℕ) (A : ℕ → Word) : Prop where
  wave : ∀ u ∈ Finset.Ico X (2*X), A u ∈ W.atoms
  supp : ∀ u ∈ Finset.Ico X (2*X), On u h (A u)

def combined (X : ℕ) (A : ℕ → Word) : Word :=
  ∑ u ∈ Finset.Ico X (2*X), A u

theorem scaled_sum {ι : Type*} {b : ι → Word} (s : Finset ι)
    (hb : ∀ i ∈ s, W.Scaled 1 (b i)) :
    W.Scaled s.card (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Waves.Scaled.zero _ _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_comm (s.card:ℝ)]
    exact (hb i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj)) zero_le_one (by positivity)

namespace SlidingTests

variable (D : SlidingTests W X h A)
include D

theorem supported (_hx : 0 < X) (hh : h ≤ X) (n : ℕ) (hn : combined X A n ≠ 0) :
    X ≤ n ∧ n ≤ 3*X := by
  have ht : ∃ u ∈ Finset.Ico X (2*X), A u n ≠ 0 := by
    by_contra! h
    apply hn
    rw [combined,Finset.sum_apply]
    exact Finset.sum_eq_zero h
  obtain ⟨u,hu,ha⟩ := ht
  obtain ⟨h₁,h₂⟩ := D.supp u hu n ha
  obtain ⟨h₃,h₄⟩ := Finset.mem_Ico.mp hu
  omega

theorem aligned (hx : 0 < X) (hh : h ≤ X) (hs : H ≤ h) :
    W.Aligned H (2*(h:ℝ)) (combined X A) where
  nonneg := by positivity
  at_zero := by
    by_contra h
    exact hx.not_ge (D.supported hx hh 0 h).1
  read i := by
    let S := Finset.Ico X (2*X)
    let T := S.filter (fun u => u ≤ (i+1)*H ∧ i*H < u+h)
    have hsub : T ⊆ Finset.Ioc (i*H-h) ((i+1)*H) := by
      intro u hu
      obtain ⟨hu,h₁,h₂⟩ := Finset.mem_filter.mp hu
      have h₃ := (Finset.mem_Ico.mp hu).1
      exact Finset.mem_Ioc.mpr ⟨by omega,h₁⟩
    have hc : T.card ≤ 2*h := by
      have hb := Finset.card_le_card hsub
      rw [Nat.card_Ioc,Nat.add_mul,one_mul] at hb
      omega
    let b (u : ℕ) := cut (i*H) ((i+1)*H) (A u)
    have he : cut (i*H) ((i+1)*H) (combined X A) = ∑ u ∈ T, b u := by
      funext n
      rw [Finset.sum_apply]
      by_cases hn : i*H < n ∧ n ≤ (i+1)*H
      · simp only [combined,b,cut,ite_eq_left hn,Finset.sum_apply]
        symm
        apply Finset.sum_subset (show T ⊆ S from Finset.filter_subset ..)
        intro u hu hu'
        by_contra hne
        obtain ⟨hl,hr⟩ := D.supp u hu n hne
        exact hu' (Finset.mem_filter.mpr ⟨hu,hl.trans hn.2,hn.1.trans hr⟩)
      · simp only [b,cut,ite_eq_right hn,Finset.sum_const_zero]
    rw [he]
    exact (scaled_sum T (fun u hu =>
      (Waves.Scaled.atom (D.wave u (Finset.mem_filter.mp hu).1)).restrict _ _)).mono
        (by positivity) (by exact_mod_cast hc)

end SlidingTests

/-- A finite sum of cuts realizing the multiplier n exactly. -/
def tapered (X : ℕ) (a : Word) : Word :=
  ∑ i ∈ Finset.range (3*X), cut i (3*X) a

theorem tapered_eq {n : ℕ} (hn : n ≤ 3*X) :
    tapered X a n = (n:ℂ) * a n := by
  rw [tapered,Finset.sum_apply]
  simp only [cut,hn,and_true]
  rw [← Finset.sum_filter]
  have hf : (Finset.range (3*X)).filter (fun i => i < n) = Finset.range n := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  simp [hf, nsmul_eq_mul]

theorem tapered_zero {n : ℕ} (hn : 3*X < n) :
    tapered X a n = 0 := by
  simp [tapered, Finset.sum_apply, cut, hn.not_ge]

theorem tapered_aligned (ha : W.Aligned H k a) :
    W.Aligned H (3*(X:ℝ)*k) (tapered X a) := by
  have ht := Waves.Aligned.sum (w := fun _ => k)
    (v := fun i => cut i (3*X) a) (Finset.range (3*X)) (fun i _ => ha.cut_mem i (3*X))
  simpa [tapered,nsmul_eq_mul] using ht

theorem tapered_supported (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) :
    InWindow (2*(X:ℝ)) 1 (tapered X (combined X A)) := by
  intro n hn
  have hu : n ≤ 3*X := le_of_not_gt fun h => hn (tapered_zero h)
  have ha : combined X A n ≠ 0 := by
    intro hz
    exact hn (by rw [tapered_eq hu,hz,mul_zero])
  have hl := (D.supported hx hh n ha).1
  have hl' : (X:ℝ) ≤ n := by exact_mod_cast hl
  have hu' : (n:ℝ) ≤ 3 * X := by exact_mod_cast hu
  rw [Real.rpow_one]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) X]

theorem sliding_identity (D : SlidingTests W X h A) (_hx : 0 < X) (hh : h ≤ X) (f : Word) :
    ip f (tapered X (combined X A)) =
      ∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h)) := by
  let S := Finset.Icc 1 (3*X)
  calc
    _ = ∑ n ∈ S, f n * conj (tapered X (combined X A) n) / (n:ℂ) := by
      refine tsum_eq_sum fun n hn => ?_
      by_cases hu : n ≤ 3*X
      · have hz : n = 0 := by
          by_contra hne
          exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hne,hu⟩)
        simp [hz]
      · simp [tapered_zero (lt_of_not_ge hu)]
    _ = ∑ n ∈ S, f n * conj (combined X A n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
      have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hl
      rw [tapered_eq hu,map_mul,Complex.conj_natCast]
      field_simp
    _ = ∑ u ∈ Finset.Ico X (2*X), ∑ n ∈ S, f n * conj (A u n) := by
      simp only [combined,Finset.sum_apply,map_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hsub : Finset.Ico u (u+h) ⊆ S := by
        intro n hn
        obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hn
        obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      symm
      refine Finset.sum_subset hsub fun n _ hn => ?_
      have hz : A u n = 0 := by
        by_contra hne
        exact hn (Finset.mem_Ico.mpr (D.supp u hu n hne))
      simp [hz]

theorem initial_best (D : SlidingTests W X h A) (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H)
    (hs : H ≤ h) (hstart : c * X * h ≤
      (∑ u ∈ Finset.Ico X (2*X), corr f (A u) (Finset.Ico u (u+h))).re) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  have he := ip_le_cost_mul_best (f := f) hH (tapered_supported D hx hh)
    (tapered_aligned (D.aligned hx hh hs))
  rw [sliding_identity D hx hh] at he
  have hh' : 0 < h := hH.trans_le hs
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (X:ℝ)*h)
  linarith

/-- Rotation by a constant phase is allowed in the family of waves. -/
def Phased (W : Waves) : Prop :=
  ∀ (a : Word), a ∈ W.atoms → ∀ t : ℂ, ‖t‖ = 1 → (t • a) ∈ W.atoms

private def phase (v : ℂ) : ℂ := if v = 0 then 1 else v / (‖v‖:ℂ)

private theorem phase_unit (v : ℂ) : ‖phase v‖ = 1 := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · rw [phase,ite_eq_right hv,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr hv)]

private theorem phase_real (v : ℂ) : conj (phase v) * v = (‖v‖:ℂ) := by
  by_cases hv : v = 0
  · simp [phase,hv]
  · have h : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
    rw [phase,ite_eq_right hv,map_div₀,Complex.conj_ofReal,div_mul_eq_mul_div,
      mul_comm (conj v),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    field_simp

theorem initial_of_norm (D : SlidingTests W X h A) (hphase : Phased W)
    (hx : 0 < X) (hh : h ≤ X) (hH : 0 < H) (hs : H ≤ h)
    (hstart : c * X * h ≤
      ∑ u ∈ Finset.Ico X (2*X), ‖corr f (A u) (Finset.Ico u (u+h))‖) :
    c/6 ≤ best W f (2*(X:ℝ)) H 1 := by
  let v (u : ℕ) := corr f (A u) (Finset.Ico u (u+h))
  let B (u : ℕ) := phase (v u) • A u
  have hB : SlidingTests W X h B := by
    refine ⟨fun u hu => hphase _ (D.wave u hu) _ (phase_unit _),?_⟩
    intro u hu n hn
    exact D.supp u hu n fun hz => hn (by simp [B,hz])
  have he (u : ℕ) : corr f (B u) (Finset.Ico u (u+h)) = (‖v u‖:ℂ) := by
    rw [← phase_real]
    unfold B
    change _ = _ * corr f (A u) (Finset.Ico u (u+h))
    unfold corr
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,map_mul]
    ring
  apply initial_best hB hx hh hH hs
  simpa only [he,Complex.re_sum,Complex.ofReal_re] using hstart

end Chowla.Ladder
