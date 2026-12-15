module

public import Chowla.Levels.Waves
public import Chowla.Levels.Windows

/-! # Aligned wave costs and lowering across different block sizes

A dilation by p maps a block of length h into at most m+1 blocks of
length H whenever p h ≤ m H. The estimate applies to either band of the
earlier ladder, without any divisibility condition on the two lengths.
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

/-- Negative weighted sum of prime restrictions for any collection of weights. -/
def lowerAverage (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) : Word :=
  ∑ p ∈ P, (w p) • (-(dilate p a))

theorem lowerAverage_apply (P : Finset ℕ) (w : ℕ → ℝ) (a : Word) (n : ℕ) :
    lowerAverage P w a n = -(∑ p ∈ P, w p • a (p*n)) := by
  simp [lowerAverage, Finset.sum_apply, dilate, Finset.sum_neg_distrib]

theorem lowerAverage_band (P : Finset ℕ) (a : Word) :
    lowerAverage P (Band.weight P) a = Band.U P a := by
  funext n
  rw [lowerAverage_apply, Band.U_eq]

namespace Waves

/-- A word has cost K on aligned H-blocks when each block, cut out
separately, is a K-scaled convex-hull word. -/
structure Aligned (W : Waves) (H : ℕ) (K : ℝ) (a : Word) : Prop where
  nonneg : 0 ≤ K
  at_zero : a 0 = 0
  read (i : ℕ) : W.Scaled K (cut (i*H) ((i+1)*H) a)

namespace Aligned

variable {W : Waves} {H h : ℕ} {K L : ℝ} {a b : Word}

theorem zero (W : Waves) (H : ℕ) : W.Aligned H 0 0 where
  nonneg := le_rfl
  at_zero := rfl
  read i := (Scaled.zero W 0).restrict (i*H) ((i+1)*H)

theorem mono (ha : W.Aligned H K a) (hkl : K ≤ L) : W.Aligned H L a where
  nonneg := ha.nonneg.trans hkl
  at_zero := ha.at_zero
  read i := (ha.read i).mono ha.nonneg hkl

theorem neg (ha : W.Aligned H K a) : W.Aligned H K (-a) where
  nonneg := ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_neg]; exact (ha.read i).neg

theorem scale (ha : W.Aligned H K a) {t : ℝ} (ht : 0 ≤ t) : W.Aligned H (t*K) (t • a) where
  nonneg := mul_nonneg ht ha.nonneg
  at_zero := by simp [ha.at_zero]
  read i := by rw [cut_smul]; exact (ha.read i).scale t

theorem add (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a+b) where
  nonneg := add_nonneg ha.nonneg hb.nonneg
  at_zero := by simp [ha.at_zero,hb.at_zero]
  read i := by
    rw [cut_add]
    exact (ha.read i).add (hb.read i) ha.nonneg hb.nonneg

theorem sub (ha : W.Aligned H K a) (hb : W.Aligned H L b) : W.Aligned H (K+L) (a-b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem sum {ι : Type*} (s : Finset ι) {w : ι → ℝ} {v : ι → Word}
    (hv : ∀ i ∈ s, W.Aligned H (w i) (v i)) :
    W.Aligned H (∑ i ∈ s, w i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero W H
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hv i (Finset.mem_insert_self ..)).add
      (ih fun j hj => hv j (Finset.mem_insert_of_mem hj))

/-- Pointwise control uses the unique aligned block at a positive integer. -/
theorem bound (ha : W.Aligned H K a) (hH : 0 < H) (n : ℕ) : ‖a n‖ ≤ K := by
  cases n with
  | zero => simpa [ha.at_zero] using ha.nonneg
  | succ n =>
    have hl : n / H * H < n+1 := Nat.lt_succ_of_le (Nat.div_mul_le_self n H)
    have hu : n+1 ≤ (n/H+1)*H := by
      rw [Nat.add_mul, one_mul]
      exact Nat.lt_div_mul_add hH
    simpa only [cut, ite_eq_left (And.intro hl hu)] using
      (ha.read (n/H)).bound ha.nonneg (n+1)

/-- Read several consecutive upper blocks as one word of the summed cost. -/
theorem cover (ha : W.Aligned H K a) (i m : ℕ) :
    W.Scaled ((m:ℝ)*K) (cut (i*H) ((i+m)*H) a) := by
  induction m with
  | zero =>
    have hz : cut (i*H) (i*H) a = 0 := by
      funext n
      simp [cut]
    rw [Nat.add_zero, hz]
    exact Scaled.zero _ _
  | succ m ih =>
    have h₁ := Nat.mul_le_mul_right H (Nat.le_add_right i m)
    have h₂ := Nat.mul_le_mul_right H (Nat.le_succ (i+m))
    rw [← Nat.add_assoc, cut_split h₁ h₂, Nat.cast_succ, add_mul, one_mul]
    exact ih.add (ha.read (i+m)) (mul_nonneg (by positivity) ha.nonneg) ha.nonneg

/-- A single dilation. Neither block length has to divide the other. -/
theorem dilation (ha : W.Aligned H K a) (hH : 0 < H) {p m : ℕ}
    (hp : 0 < p) (hsize : p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (dilate p a) := by
  refine ⟨mul_nonneg (by positivity) ha.nonneg, ?_, ?_⟩
  · simp [dilate, ha.at_zero]
  intro i
  let j := p * (i*h) / H
  have hl : j*H ≤ p * (i*h) := Nat.div_mul_le_self _ _
  have hu : p * (i*h) < j*H + H := Nat.lt_div_mul_add hH
  have he : cut (i*h) ((i+1)*h) (dilate p a) =
      cut (i*h) ((i+1)*h) (dilate p (cut (j*H) ((j+(m+1))*H) a)) := by
    funext n
    by_cases hn : i*h < n ∧ n ≤ (i+1)*h
    · have hlo : j*H < p*n := lt_of_le_of_lt hl (Nat.mul_lt_mul_of_pos_left hn.1 hp)
      have hhi : p*n ≤ (j+(m+1))*H := by
        have h₁ := Nat.mul_le_mul_left p hn.2
        rw [Nat.add_mul i 1, one_mul, Nat.mul_add] at h₁
        rw [Nat.add_mul, Nat.add_mul, one_mul]
        omega
      simp only [cut, dilate, ite_eq_left hn, ite_eq_left (And.intro hlo hhi)]
    · simp only [cut, ite_eq_right hn]
  rw [he]
  exact ((ha.cover j (m+1)).dilate_mem hp).restrict _ _

/-- The bound for all convex averages of dilations in the ladder. -/
theorem lower (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ} {m : ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ m*H) :
    W.Aligned h (((m+1 : ℕ):ℝ)*K) (lowerAverage P w a) := by
  have hsum : ∑ p ∈ P, w p * (((m+1 : ℕ):ℝ)*K) = (((m+1 : ℕ):ℝ)*K) := by
    rw [← Finset.sum_mul, hm, one_mul]
  have hb (p : ℕ) (hmem : p ∈ P) :
      W.Aligned h (w p * (((m+1 : ℕ):ℝ)*K)) (w p • (-(dilate p a))) :=
    (ha.dilation hH (hp p hmem).1 (hp p hmem).2).neg.scale (hw p hmem)
  exact hsum ▸ sum P hb

theorem lower_three (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ 2*H) :
    W.Aligned h (3*K) (lowerAverage P w a) := by
  simpa using ha.lower hH hw hm hp

theorem lower_two (ha : W.Aligned H K a) (hH : 0 < H) {P : Finset ℕ}
    {w : ℕ → ℝ} (hw : ∀ p ∈ P, 0 ≤ w p) (hm : ∑ p ∈ P, w p = 1)
    (hp : ∀ p ∈ P, 0 < p ∧ p*h ≤ H) :
    W.Aligned h (2*K) (lowerAverage P w a) := by
  have hp' : ∀ p ∈ P, 0 < p ∧ p*h ≤ 1*H := by simpa using hp
  simpa using ha.lower hH hw hm hp'

end Aligned

/-- Cost at level zero has no block restriction. Level j+1 uses length H B^j. -/
def levelCost (W : Waves) (H B : ℕ) : Harmonic.Cost
  | 0, k, _ => 0 ≤ k
  | j+1, k, a => W.Aligned (H * B ^ j) k a

theorem levelCost_rules (W : Waves) {H B : ℕ} (hH : 0 < H) (hB : 0 < B) {P : Finset ℕ}
    (hp : ∀ p ∈ P, Nat.Prime p) (hP : P.Nonempty) (hband : ∀ p ∈ P, p ≤ 2*B) :
    Harmonic.CostRules (W.levelCost H B) P where
  mono := by
    intro j k k' a ha hk
    cases j with
    | zero => exact le_trans ha hk
    | succ j => exact Aligned.mono ha hk
  scale := by
    intro j k t a ha ht
    cases j with
    | zero => exact mul_nonneg ht ha
    | succ j => exact Aligned.scale ha ht
  sub := by
    intro j k l a b ha hb
    cases j with
    | zero => exact add_nonneg ha hb
    | succ j => exact Aligned.sub ha hb
  lower := by
    intro j k a ha
    cases j with
    | zero =>
      have hk : 0 ≤ k := Aligned.nonneg ha
      exact mul_nonneg (by norm_num) hk
    | succ j =>
      rw [← lowerAverage_band]
      have hc (p : ℕ) (hmem : p ∈ P) :
          0 < p ∧ p*(H * B ^ j) ≤ 2 * (H * B ^ (j+1)) := by
        refine ⟨(hp p hmem).pos, ?_⟩
        apply le_trans (Nat.mul_le_mul_right (H * B ^ j) (hband p hmem))
        rw [pow_succ]
        exact le_of_eq (by ring)
      exact Aligned.lower_three ha (by positivity) (fun p _ => Band.weight_nonneg P p)
        (Band.sum_weight hp hP) hc
  unit := by
    intro a ha
    have hu : W.Aligned H 1 a := by simpa only [levelCost, pow_zero, mul_one] using ha
    exact hu.bound hH

end Waves
end Chowla.Levels

