module

public import Chowla.Clusters.Frequency

/-! # Uniform constants over the bounded family of radii and repeated lifts -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Clusters.Frame

variable {α : Type*} (F : Frame α) {C R σ θ : ℝ} {i r : ℕ}

lemma packConst_mono (h : C ≤ R) : F.packConst C ≤ F.packConst R := by
  unfold packConst
  exact Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono h))
      (Nat.pow_le_pow_left (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono h)
        (by norm_num))) _)) (width_mono (F.outer_mono h))

lemma moveConst_mono (h : C ≤ R) : moveConst C ≤ moveConst R := by
  unfold moveConst
  exact Nat.mul_le_mul (width_mono (mul_le_mul_of_nonneg_left h (by norm_num)))
    (Nat.add_le_add (Nat.pow_le_pow_left (width_mono h) _) (Nat.pow_le_pow_left (width_mono h) _))

lemma width_lt_pack : 2 * width (F.outer C) < F.packConst C := by
  have he : 1 ≤ width C := width_pos C
  have ha : 1 ≤ width (2*F.outer C) := width_pos _
  have h₁ : 4 ≤ 4 * width C := by omega
  have h₂ : 1 ≤ (width (2*F.outer C))^2 := one_le_pow₀ ha
  have h₃ : 4 ≤ 4 * width C * (width (2*F.outer C))^2 :=
    h₁.trans (Nat.le_mul_of_pos_right _ h₂)
  exact Nat.mul_lt_mul_of_pos_right (by omega) (width_pos _)

/-- Width is automatic once the terminal packing bound fits the
available N^0.96 power. -/
theorem ready_of_height (hC : 1/10 ≤ C) (hN : 1 ≤ F.N)
    (hbig : 2 ≤ F.N ^ ((3 : ℝ)/10000))
    (hH : F.Q^(3*F.d) ≤ F.H)
    (hQ : 6 * ((2 : ℝ)^F.d)^2 * F.grow (F.outer (F.radii C 11)) < F.Q^F.d)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100))
    (hσ : F.weak ≤ σ) (hθ : F.weak ≤ θ) (hu : θ ≤ 1) : F.Ready C σ θ := by
  refine ⟨hC,hN,hbig,F.small_of_height hH hQ,?_,hσ,hθ,hu⟩
  have ht : (2:ℝ) * width (F.outer (F.radii C 11)) < F.packConst (F.radii C 11) := by
    exact_mod_cast F.width_lt_pack
  exact ht.trans_le (hk.trans (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)))

lemma lifted_radii (hr : r ∈ F.P) (β : α → ℝ) (C : ℝ) (i : ℕ) :
    (F.lifted r hr β).radii C i = F.radii C i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [radii_succ,radii_succ,ih]
    rfl

lemma lifted_height (hr : r ∈ F.P) (β : α → ℝ) :
    F.H ≤ (F.lifted r hr β).H :=
  le_mul_of_one_le_left F.hH.le (one_le_pow₀ (F.hQ.trans (F.band r hr).1))

lemma small_lifted (hr : r ∈ F.P) (β : α → ℝ) (hC : 0 ≤ C) (h : F.Small C) :
    (F.lifted r hr β).Small C := by
  have hq := F.Qpos
  change 2*(2*F.Q)^F.d * (3*(2*F.Q)^F.d * (C / (F.lifted r hr β).H)) < 1
  apply lt_of_le_of_lt _ h
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hC F.hH (F.lifted_height hr β)) (by positivity)) (by positivity)

variable {F}

lemma Ready.lift (h : F.Ready C σ θ) (hr : r ∈ F.P) (β : α → ℝ) :
    (F.lifted r hr β).Ready C σ θ := by
  refine ⟨h.hC,h.hN,h.hbig,?_,?_,h.hσ,h.hθ,h.upper⟩
  · rw [lifted_radii]
    have hC := h.nonneg.trans (F.radii_ge h.nonneg 11)
    exact F.small_lifted hr β (F.grow_nonneg (hC.trans (F.le_outer hC))) h.hsmall
  · rw [lifted_radii]
    exact h.hwidth

variable [Fintype α] [DecidableEq α]

/-- One cover at each required radius, with an exceptional-point constant
independent of the round and of the index of that radius. -/
theorem Ready.cover (h : F.Ready C σ θ)
    (hk : (F.packConst (F.radii C 11) : ℝ) ≤ F.N^((96 : ℝ)/100)) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii C i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii C i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) * Fintype.card α * F.N^((4 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.small hi)
  have hl : (F.packConst (F.radii C i) : ℝ) ≤ (F.packConst (F.radii C 11) : ℝ) :=
    Nat.cast_le.mpr (F.packConst_mono (F.radii_mono h.nonneg hi))
  have hw : (2 : ℝ) * width (F.radii C i) ≤ F.N^((99 : ℝ)/100) :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (width_mono (F.le_outer hc))) (by norm_num)).trans
      ((h.width_lt hi).le.trans (Real.rpow_le_rpow_of_exponent_le h.hN (by norm_num)))
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_power hc hs h.hN (hl.trans hk) hw
  exact ⟨K,bad,hK,hb,hr,hsize,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)) (Real.rpow_nonneg h.pos.le _))⟩

/-- A single movement-exception constant is sufficient at all cover radii. -/
theorem Ready.exceptions (h : F.Ready C σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii C i)) r F.cutoff).card : ℝ) ≤
      2 * (moveConst (F.outer (F.radii C 11)) : ℝ) * Fintype.card α * F.N^((105 : ℝ)/100) := by
  have hc := h.nonneg.trans (F.radii_ge h.nonneg i)
  have hd := hc.trans (F.le_outer hc)
  have hs := F.small_mono (F.le_grow hd) (h.small hi)
  apply (F.exceptional_power hr hs hd).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (moveConst_mono (F.outer_mono (F.radii_mono h.nonneg hi)))) (by norm_num)

end Chowla.Clusters.Frame
