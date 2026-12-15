module

public import Chowla.CentralLift.Cover
public import Chowla.CentralLift.Move

/-! # Explicit powers with boundedly many horizontal colours -/

@[expose] public section
noncomputable section
open Finset Chowla.Lift Chowla.Clusters
namespace Chowla.CentralLift.System

variable {α ι : Type*} [Fintype α] [DecidableEq α] (F : System α ι) {C : ℝ}

/-- The threshold N^0.99 gives a cost O(N^0.02) per original vertex. -/
theorem covering_power (hC : 0 ≤ C) (hs : F.Small (F.outer C)) (hN : 1 ≤ F.N)
    (hpack : (F.packConst C : ℝ) ≤ F.N^((98 : ℝ)/100))
    (ht : F.occupancy < F.threshold) :
    ∃ K bad, F.Covers C F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular C F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst C : ℝ) * Fintype.card α * F.N^((2 : ℝ)/100) := by
  have hp := zero_lt_one.trans_le hN
  have hk : F.N^((198:ℝ)/100) ≤ (F.threshold : ℝ)^2 := by
    rw [show (198:ℝ)/100 = 99/100 * (↑(2:ℕ) : ℝ) by norm_num,Real.rpow_mul_natCast hp.le]
    exact pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) _
  have hwin : F.packConst C * F.P.card ≤ F.threshold^2 := by
    have h : (F.packConst C : ℝ)*F.N ≤ (F.threshold : ℝ)^2 := by
      apply (mul_le_mul_of_nonneg_right hpack hp.le).trans
      rw [show F.N^((98:ℝ)/100)*F.N = F.N^((198:ℝ)/100) by
        rw [show (198:ℝ)/100 = 98/100 + 1 by norm_num,Real.rpow_add hp,Real.rpow_one]]
      exact hk
    change (F.packConst C : ℝ)*(F.P.card : ℝ) ≤ (F.threshold : ℝ)^2 at h
    exact_mod_cast h
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering hC hs ht hwin
  refine ⟨K,bad,hK,hb,hr,hsize,?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((198:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [mul_assoc _ (F.N^((2 : ℝ)/100)), ← Real.rpow_add hp,
    show (2 : ℝ)/100 + 198/100 = 2 by norm_num, Real.rpow_two]
  change (bad.card : ℝ)*(F.threshold : ℝ)^2 ≤
    (F.packConst C : ℝ)*Fintype.card α*(F.P.card : ℝ)^2
  exact_mod_cast he

/-- Common exceptional set of size at most 2 moveConst(C)|A|N^1.05. -/
theorem exceptional_power {r : ℕ} (hr : r ∈ F.P) (hs : F.Small C) :
    ((F.exceptional C r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst C : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have h := F.pos.ge_one ⟨r,hr⟩
  have hp := zero_lt_one.trans_le h
  have ha : ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * F.N^2 := by
    change ((F.exceptional C r F.cutoff).card : ℝ) * F.cutoff ≤
      (F.moveConst C : ℝ) * Fintype.card α * (F.P.card:ℝ)^2
    exact_mod_cast F.exceptional_le hr hs F.cutoff
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp ((95:ℝ)/100))
  apply (mul_le_mul_of_nonneg_left (F.pos.cutoff_upper h) (Nat.cast_nonneg _)).trans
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
  refine ⟨(Nat.cast_le.mpr h.1).trans F.pos.cutoff_le, ?_⟩
  apply (Nat.cast_le.mpr h.2).trans
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left F.pos.cutoff_le hn).trans
  apply le_of_eq
  rw [show (195 : ℝ)/100 = 1 + 95/100 by norm_num,
    Real.rpow_add_of_nonneg hn (by norm_num) (by norm_num), Real.rpow_one]

/-- Movement at the stated 0.989 source exponent, retaining at least half. -/
theorem move_power {r p q : ℕ} {x y : α} {E : Edges α} {S : Finset (Pt α)}
    (he : F.Respects E) (hC : F.base ≤ C) (hs : F.Small (F.grow C))
    (hbig : 8 ≤ F.N ^ ((28 : ℝ)/1000))
    (hwidth : (2 : ℝ) * F.occupancy < F.N^((989 : ℝ)/1000))
    (hxy : (p,q) ∈ E x y) (hg : (x,y,p,q) ∉ F.exceptional C r F.cutoff)
    (hc : F.Cluster C S) (hz : (x,r) ∈ S) (hm : F.N^((989 : ℝ)/1000) ≤ S.card)
    (hmatch : ∀ a ∈ S, ∃ b, (p,q) ∈ E a.1 b) :
    ∃ T, F.Cluster (F.outer C) T ∧ (y,r) ∈ T ∧ S.card ≤ 2*T.card ∧
      ∀ v ∈ T, ∃ a, (a,v.2) ∈ S ∧ (p,q) ∈ E a v.1 := by
  have hN := F.pos.ge_one ⟨p,(he.1 hxy).1⟩
  obtain ⟨h₁,h₂⟩ := F.pos.cutoff_comparison hN hbig hm
  have hL : 2 * F.occupancy < S.card := by exact_mod_cast hwidth.trans_le hm
  exact F.move_except he hC hs hxy hg hc hz hL h₁ h₂ hmatch

end Chowla.CentralLift.System
