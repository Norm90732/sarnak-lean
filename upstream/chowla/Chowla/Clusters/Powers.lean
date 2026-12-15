module

public import Chowla.Clusters.Cover
public import Chowla.Clusters.Move
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Explicit exponents for covering and movement

The only largeness requirements are displayed as inequalities on Q,
H and N. The constants in the failures depend only on d and C.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C : ℝ}

/-- The paper's condition H ≥ Q^(3d) suffices for the coprime argument
once Q^d exceeds a constant depending only on C and d. -/
theorem small_of_height (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * C < F.Q^F.d) : F.Small C := by
  unfold Small
  have h := F.Qpos
  calc
    _ = ((F.Q^F.d)^2 * (6 * ((2 : ℝ)^F.d)^2 * C)) / F.H := by rw [mul_pow]; ring
    _ < _ := by
      rw [div_lt_iff₀ F.hH, one_mul]
      apply lt_of_lt_of_le _ hH
      refine (mul_lt_mul_of_pos_left hQ (by positivity : 0 < (F.Q^F.d)^2)).trans_eq ?_
      rw [Nat.mul_comm, pow_mul]
      ring

/-- Number of prime labels as a real scalar. -/
def N : ℝ := F.P.card

def threshold : ℕ := ⌈F.N ^ ((99 : ℝ)/100)⌉₊
def cutoff : ℕ := ⌊F.N ^ ((95 : ℝ)/100)⌋₊

lemma ge_one (h : F.P.Nonempty) : 1 ≤ F.N := by
  have he : 1 ≤ F.P.card := card_pos.mpr h
  unfold N
  exact_mod_cast he

lemma threshold_le {m : ℕ} : F.threshold ≤ m ↔ F.N ^ ((99 : ℝ)/100) ≤ m :=
  Nat.ceil_le

lemma cutoff_le : (F.cutoff : ℝ) ≤ F.N ^ ((95 : ℝ)/100) :=
  Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

lemma cutoff_upper (h : 1 ≤ F.N) : F.N ^ ((95 : ℝ)/100) ≤ 2 * F.cutoff := by
  have hu : F.N ^ ((95 : ℝ)/100) < (F.cutoff : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 1 ≤ F.N ^ ((95 : ℝ)/100) := Real.one_le_rpow h (by norm_num)
  have hpos : 1 ≤ F.cutoff := by
    simpa only [cutoff,Nat.floor_one] using Nat.floor_mono hlo
  have hpos' : (1 : ℝ) ≤ F.cutoff := by exact_mod_cast hpos
  linarith

lemma cutoff_comparison {m : ℕ} (h : 1 ≤ F.N) (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hm : F.N ^ ((989 : ℝ)/1000) ≤ (m : ℝ)) :
    4*F.cutoff ≤ m ∧ 8 * (F.P.card * F.cutoff) ≤ m^2 := by
  have hpos := zero_lt_one.trans_le h
  have hN := hpos.le
  constructor
  · have h4 : (4 : ℝ) ≤ F.N ^ ((39 : ℝ)/1000) :=
      (by norm_num : (4 : ℝ) ≤ 8).trans (hbig.trans
        (Real.rpow_le_rpow_of_exponent_le h (by norm_num)))
    have h1 : (4 : ℝ) * F.cutoff ≤ m := by
      apply (mul_le_mul h4 F.cutoff_le (Nat.cast_nonneg _) (by positivity)).trans
      rw [← Real.rpow_add hpos, show (39 : ℝ)/1000 + 95/100 = 989/1000 by norm_num]
      exact hm
    exact_mod_cast h1
  · have h2 : (8 : ℝ) * (F.N * F.cutoff) ≤ (m : ℝ)^2 := by
      refine (mul_le_mul hbig (mul_le_mul_of_nonneg_left F.cutoff_le hN)
        (by positivity) (by positivity)).trans ?_
      apply le_trans _ (pow_le_pow_left₀ (by positivity) hm 2)
      rw [← Real.rpow_mul_natCast hN,
        show F.N * F.N^((95:ℝ)/100) = F.N^(1 + (95:ℝ)/100) by
          rw [Real.rpow_add hpos,Real.rpow_one], ← Real.rpow_add hpos]
      norm_num
    unfold N at h2
    exact_mod_cast h2

variable [Fintype α] [DecidableEq α]

theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hm : (F.packConst C : ℝ) ≤ F.N^((96 : ℝ)/100))
    (ht : (2 : ℝ) * width C ≤ F.N^((99 : ℝ)/100)) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hn : 0 < F.P.card := Nat.cast_pos.mp hp
  let η := F.N ^ ((-1 : ℝ)/100)
  have hη : 0 < η := Real.rpow_pos_of_pos hp _
  have hcut : η * F.P.card ≤ (F.threshold : ℝ) := by
    change η * F.N ≤ _
    unfold η
    rw [show F.N^((-1:ℝ)/100) * F.N = F.N^((99:ℝ)/100) by
      rw [show (99:ℝ)/100 = -1/100 + 1 by norm_num, Real.rpow_add hp, Real.rpow_one]]
    exact Nat.le_ceil _
  have hM : (F.packConst C : ℝ) ≤ η^4 * F.P.card := by
    change _ ≤ η^4 * F.N
    unfold η
    rw [← Real.rpow_mul_natCast hp.le]
    apply hm.trans_eq
    rw [show (96:ℝ)/100 = (-1/100) * (↑(4:ℕ) : ℝ) + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one]
  have ht' : 2 * width C ≤ F.threshold := by
    have h' : (2 : ℝ) * width C ≤ F.threshold := ht.trans (Nat.le_ceil _)
    exact_mod_cast h'
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_relative hC hs hη hn hM ht' hcut
  refine ⟨K,bad,hK,hb,hr,hsize,he.trans_eq ?_⟩
  unfold η
  rw [div_eq_mul_inv, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le]
  norm_num

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) (hC : 0 ≤ C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    unfold N
    exact_mod_cast F.exceptional_le hr hs hC F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.cutoff_upper h) (Nat.cast_nonneg _)).trans
  rw [mul_left_comm _ (2 : ℝ)]
  apply (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_assoc _ (F.N ^ ((105 : ℝ)/100)), ← Real.rpow_add hp,
    show (105 : ℝ)/100 + 95/100 = 2 by norm_num, Real.rpow_two]
  exact le_of_eq (by ring)

omit [DecidableEq α] in
theorem good_power {e : Arc α} {r : ℕ} (h : F.Good C r F.cutoff e) :
    ((F.first C r e).card : ℝ) ≤ F.N^((95 : ℝ)/100) ∧
    ((F.second C r e).card : ℝ) ≤ F.N^((195 : ℝ)/100) := by
  have hn : 0 ≤ F.N := Nat.cast_nonneg _
  refine ⟨(Nat.cast_le.mpr h.1).trans F.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : 1/10 ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * width C < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.ge_one ⟨p,(he hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.cutoff_comparison hN hbig hm
  have hL : 2 * width C < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.Clusters.Frame
