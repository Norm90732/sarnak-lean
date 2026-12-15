module

public import Chowla.Bins.Existence
public import Chowla.Entropy.StageBins
public import Chowla.Sample.Ranges
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Disjoint slots on the deterministic schedule

The slots are sampled once for each site. A stage is a row of consecutive
sites and a block consists of all rows before a given cut. The growth of
the schedule pays for the product of the upper endpoints.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Chowla.Entropy Chowla.Sample.Schedule
open Chowla.Entropy.StageBins (Label chosen)
namespace Chowla.Bins

structure Supply (Q : ℕ) where
  ranges : Ranges Q
  site : ℕ → Slot
  volume : ∀ t, v Q t ≤ (site t).V
  volume_le : ∀ t, (site t).V ≤ v Q t + 1
  adm : ∀ t, Admissible (n Q) ((X Q t)^4) (((X Q t)^4)^Real.exp (34*v Q t)) (site t)

namespace Supply

variable {Q : ℕ}

theorem «exists» (h : Ranges Q) : Nonempty (Supply Q) := by
  have hl (t : ℕ) : X Q 0 ≤ (X Q t)^4 := (X_mono Q (Nat.zero_le t)).trans
    (le_self_pow₀ (X_gt_one Q t).le (by decide))
  let slots (t : ℕ) := exists_slot_bounded h.hn
    (h.large.trans (hl t)) (h.wide.trans (hl t)) (h.hv t)
  exact ⟨⟨h, fun t => (slots t).choose, fun t => (slots t).choose_spec.1,
    fun t => (slots t).choose_spec.2.1, fun t => (slots t).choose_spec.2.2⟩⟩

variable (s : Supply Q)

abbrev stage (j : ℕ) (i : Fin (k Q)) : Slot := s.site (j*k Q + i.val)
abbrev block (r : ℕ) (ji : Fin r × Fin (k Q)) : Slot := s.stage ji.1.val ji.2

theorem site_X (t : ℕ) (a : (s.site t).Label) :
    X Q t * ((s.site t).bin a).x ≤ X Q (t+1) := by
  obtain ⟨p,hp⟩ := card_pos.mp ((s.site t).bin a).m_pos
  exact (mul_le_mul_of_nonneg_left ((((s.site t).bin a).lo p hp).trans
    ((s.adm t).hi a p hp).le) (X_pos ..).le).trans (s.ranges.next t)

theorem site_lower (t : ℕ) : ∀ p ∈ (s.site t).S, X Q t < (p : ℝ) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact (lt_self_pow₀ (X_gt_one Q t) (by decide : 1 < 4)).trans_le
    (((s.adm t).lo a).trans (((s.site t).bin a).lo p ha))

theorem site_upper (t : ℕ) : ∀ p ∈ (s.site t).S, (p : ℝ) < X Q (t+1) := by
  intro p hp
  obtain ⟨a, _, ha⟩ := mem_biUnion.mp hp
  exact ((s.adm t).hi a p ha).trans_le
    ((le_mul_of_one_le_left (by have := X_pos Q t; positivity)
      (X_gt_one Q t).le).trans (s.ranges.next t))

theorem site_separate : StageBins.Separate s.site := by
  have disj (i j : ℕ) (h : i < j) : Disjoint (s.site i).S (s.site j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    exact (s.site_lower j p hj).not_ge ((s.site_upper i p hi).le.trans (X_mono Q h))
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact disj i j h
  · exact (disj j i h).symm

theorem stage_separate (j : ℕ) : StageBins.Separate (s.stage j) := by
  intro i i' h
  exact s.site_separate (show j*k Q + i.val ≠ j*k Q + i'.val from
    fun he => h (Fin.ext (Nat.add_left_cancel he)))

theorem stage_lower (j : ℕ) : ∀ p ∈ StageBins.S (s.stage j), X Q (j*k Q) < (p : ℝ) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  exact (X_mono Q (Nat.le_add_right _ i.val)).trans_lt (s.site_lower _ p hi)

theorem stage_upper (j : ℕ) :
    ∀ p ∈ StageBins.S (s.stage j), (p : ℝ) < X Q ((j+1)*k Q) := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  apply (s.site_upper (j*k Q + i.val) p hi).trans_le
  apply X_mono
  rw [Nat.succ_mul, Nat.add_assoc]
  exact Nat.add_le_add_left i.isLt _

theorem stage_coprime (j : ℕ) {M : ℕ}
    (h : ∀ p : ℕ, p.Prime → p ∣ M → (p : ℝ) ≤ X Q (j*k Q)) :
    (StageBins.q (s.stage j)).Coprime M := by
  refine Nat.Coprime.prod_left fun i _ => Nat.Coprime.prod_left fun a _ =>
    Nat.Coprime.prod_left fun p hp => ?_
  have hmem : p ∈ StageBins.S (s.stage j) :=
    mem_biUnion.mpr ⟨i, mem_univ _, (s.stage j i).bin_subset a hp⟩
  have hprime := StageBins.prime _ hmem
  exact hprime.coprime_iff_not_dvd.mpr fun hd =>
    (s.stage_lower j p hmem).not_ge (h p hprime hd)

theorem block_separate (r : ℕ) : StageBins.Separate (s.block r) := by
  have disj (i j : Fin r × Fin (k Q)) (h : i.1.val < j.1.val) :
      Disjoint (s.block r i).S (s.block r j).S := by
    refine disjoint_left.mpr fun p hi hj => ?_
    have hlo := s.stage_lower j.1.val p (mem_biUnion.mpr ⟨j.2, mem_univ _, hj⟩)
    have hhi := s.stage_upper i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
    exact hlo.not_ge (hhi.le.trans (X_mono Q (Nat.mul_le_mul_right _ h)))
  rintro ⟨i,x⟩ ⟨j,y⟩ hij
  rcases lt_trichotomy i.val j.val with h | h | h
  · exact disj (i,x) (j,y) h
  · have he : i = j := Fin.ext h
    subst j
    exact s.stage_separate i.val (show x ≠ y by rintro rfl; exact hij rfl)
  · exact (disj (j,y) (i,x) h).symm

theorem block_lower (r : ℕ) : ∀ p ∈ StageBins.S (s.block r), 2*Q < p := by
  intro p hp
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
  have hl := s.stage_lower i.1.val p (mem_biUnion.mpr ⟨i.2, mem_univ _, hi⟩)
  have hQ : (2 : ℝ) ≤ Q := by exact_mod_cast s.ranges.hQ
  have h : 2*(Q : ℝ) < (p : ℝ) :=
    (le_self_pow₀ (by linarith : 1 ≤ 2*(Q : ℝ)) (by decide : (2 : ℕ) ≠ 0)).trans_lt
      ((s.ranges.base.trans (X_mono Q (Nat.zero_le _))).trans_lt hl)
  exact_mod_cast h

/-- A consecutive family of one-step growth bounds telescopes. -/
private theorem chain (Y : ℕ → ℝ) {r : ℕ} (f : Fin r → ℝ)
    (hf : ∀ i, 0 ≤ f i) (h : ∀ i, Y i.val * f i ≤ Y (i.val+1)) :
    Y 0 * ∏ i, f i ≤ Y r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (ih (fun i => f i.castSucc) (fun i => hf i.castSucc) (fun i => h i.castSucc))
        (hf _)).trans (h (Fin.last r))

theorem stage_X (j : ℕ) (a : Label (s.stage j)) :
    X Q (j*k Q) * Fixed.X (chosen (s.stage j) a) ≤ X Q ((j+1)*k Q) := by
  rw [Nat.succ_mul]
  exact chain (fun i => X Q (j*k Q + i))
    (fun i => (chosen (s.stage j) a i).x)
    (fun i => (chosen (s.stage j) a i).x_pos.le) (fun i => s.site_X _ (a i))

theorem block_X (r : ℕ) (a : Label (s.block r)) :
    X Q 0 * Fixed.X (chosen (s.block r) a) ≤ X Q (r*k Q) := by
  rw [Fixed.X, Fintype.prod_prod_type]
  have h := chain (fun j => X Q (j*k Q))
    (fun j : Fin r => Fixed.X (chosen (s.stage j.val) (fun i => a (j,i))))
    (fun _ => (Fixed.X_pos _).le) (fun j => s.stage_X j.val (fun i => a (j,i)))
  rw [zero_mul] at h
  exact h

theorem stage_x_le (j : ℕ) (a : Label (s.stage j)) (i : Fin (k Q)) :
    (chosen (s.stage j) a i).x ≤ Fixed.X (chosen (s.stage j) a) := by
  let b := chosen (s.stage j) a
  rw [Fixed.X, ← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (b i).x_pos.le (one_le_prod₀ fun j _ => (b j).hx)

theorem stage_cap (j : ℕ) (hj : j < m Q) (a : Label (s.stage j)) :
    Fixed.cap (chosen (s.stage j) a) ≤ R Q j := by
  let b := chosen (s.stage j) a
  have hu : Fixed.X b ≤ X Q ((j+1)*k Q) :=
    (le_mul_of_one_le_left (Fixed.X_pos b).le (X_gt_one Q (j*k Q)).le).trans (s.stage_X j a)
  calc
    _ ≤ ∏ _ : Fin (k Q), Chowla.Sample.Schedule.cmp Q j := by
      refine prod_le_prod₀ (fun i _ => (b i).cap_pos.le) (fun i _ => ?_)
      exact ((s.adm _).cap (a i)).trans
        ((mul_le_mul_of_nonneg_left (Real.log_le_log (b i).x_pos
          ((s.stage_x_le j a i).trans hu)) (by positivity)).trans (s.ranges.cap j hj))
    _ = R Q j := by rw [prod_const, card_univ, Fintype.card_fin]; rfl

theorem stage_v (Q j : ℕ) (i : Fin (k Q)) :
    v Q (j*k Q + i.val) = v Q (j*k Q) := by
  unfold v
  by_cases hj : j < h Q
  · have hu : j*k Q + i.val < h Q*k Q := by
      calc
        _ < j*k Q + k Q := Nat.add_lt_add_left i.isLt _
        _ = (j+1)*k Q := (Nat.succ_mul _ _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ hj
    rw [ite_eq_left hu, ite_eq_left ((Nat.le_add_right _ _).trans_lt hu)]
  · have hl := Nat.mul_le_mul_right (k Q) (not_lt.mp hj)
    rw [ite_eq_right (not_lt.mpr (hl.trans (Nat.le_add_right _ _))),
      ite_eq_right (not_lt.mpr hl)]

theorem stage_budget (j : ℕ) :
    StageBins.budget (s.stage j) ≤ 8 * k Q / v Q (j*k Q) := by
  have hv : 0 < v Q (j*k Q) := zero_lt_one.trans_le (s.ranges.hv _)
  calc
    _ ≤ ∑ _ : Fin (k Q), 8 / v Q (j*k Q) := by
      refine sum_le_sum fun i _ => div_le_div_of_nonneg_left (by norm_num) hv ?_
      rw [← stage_v Q j i]
      exact s.volume _
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Supply
end Chowla.Bins
