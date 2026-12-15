module

public import Chowla.Levels.Sliding

/-! # The support-restricted supremum used at the last block length -/

@[expose] public section
noncomputable section

open scoped ComplexConjugate

namespace Chowla.Levels

variable {W : Waves} {f a : Word} {H : ℕ} {k : ℝ}

/-- Intersecting a test with a subinterval is free on every block. -/
theorem Waves.Aligned.cut_mem (h : W.Aligned H k a) (l r : ℕ) :
    W.Aligned H k (cut l r a) where
  nonneg := h.nonneg
  at_zero := by simp [cut]
  read i := by
    have he : cut (i*H) ((i+1)*H) (cut l r a) =
        cut l r (cut (i*H) ((i+1)*H) a) := by
      funext n
      simp only [cut]
      split_ifs <;> rfl
    rw [he]
    exact (h.read i).restrict l r

/-- Restriction to any other block length h ≤ mH multiplies cost by
at most m+1, including when an old endpoint lies inside a new block. -/
theorem Waves.Aligned.realign (ha : W.Aligned H k a) (hH : 0 < H) {h m : ℕ}
    (hsize : h ≤ m*H) :
    W.Aligned h (((m+1:ℕ):ℝ)*k) a := by
  have hd : dilate 1 a = a := by funext n; simp [dilate]
  simpa only [hd] using
    ha.dilation hH (by norm_num : 0 < 1) (show 1*h ≤ m*H by simpa using hsize)

namespace Harmonic

/-- Real correlations attained by aligned tests of cost one. -/
def values (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : Set ℝ :=
  {x | ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ (ip f a).re = x}

/-- The quantity b_f(Z,H,r). -/
def best (W : Waves) (f : Word) (Z : ℝ) (H : ℕ) (r : ℝ) : ℝ :=
  sSup (values W f Z H r)

variable {Z r v : ℝ}

theorem values_zero : (0:ℝ) ∈ values W f Z H r := by
  refine ⟨0, fun n hn => (hn rfl).elim,
    (Waves.Aligned.zero W H).mono zero_le_one, ?_⟩
  simp [ip]

theorem values_bdd (hH : 0 < H) : BddAbove (values W f Z H r) := by
  let S := Finset.Iic ⌈Z * (2:ℝ)^r⌉₊
  refine ⟨∑ n ∈ S, ‖f n‖ / (n:ℝ), ?_⟩
  rintro x ⟨b,hb,hc,rfl⟩
  have he : ip f b = ∑ n ∈ S, f n * conj (b n) / (n:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    have hz : b n = 0 := by
      by_contra hne
      apply hn
      apply Finset.mem_Iic.mpr
      exact_mod_cast ((hb n hne).2.trans (Nat.le_ceil _))
    simp [hz]
  exact (Complex.re_le_norm _).trans <| he ▸ by
    refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun n _ => ?_
    rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (norm_nonneg _) (hc.bound hH n)) (by positivity)

theorem best_le (h : ∀ a : Word, InWindow Z r a → W.Aligned H 1 a → (ip f a).re ≤ v) :
    best W f Z H r ≤ v := by
  apply csSup_le ⟨0,values_zero⟩
  rintro x ⟨a,ha,hk,rfl⟩
  exact h a ha hk

theorem exists_gt_of_lt_best (h : v < best W f Z H r) :
    ∃ a : Word, InWindow Z r a ∧ W.Aligned H 1 a ∧ v < (ip f a).re := by
  by_contra! hn
  exact h.not_ge (best_le hn)

theorem ip_le_best (hH : 0 < H) (ha : InWindow Z r a) (hc : W.Aligned H 1 a) :
    (ip f a).re ≤ best W f Z H r :=
  le_csSup (values_bdd hH) ⟨a,ha,hc,rfl⟩

theorem best_nonneg (hH : 0 < H) : 0 ≤ best W f Z H r :=
  le_csSup (values_bdd hH) values_zero

theorem ip_real_smul (f a : Word) (t : ℝ) : ip f (t • a) = t • ip f a := by
  unfold ip
  rw [Complex.real_smul, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

theorem ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : (ip f a).re ≤ k * best W f Z H r := by
  rcases hc.nonneg.eq_or_lt with h|h
  · have hz : a = 0 := by
      funext n
      exact norm_le_zero_iff.mp ((hc.bound hH n).trans_eq h.symm)
    simp [hz,← h,ip]
  · have hk := hc.scale (inv_nonneg.mpr h.le)
    rw [inv_mul_cancel₀ h.ne'] at hk
    have hi := ip_le_best (f := f) hH (ha.scale k⁻¹) hk
    rw [ip_real_smul, Complex.smul_re, smul_eq_mul] at hi
    exact (inv_mul_le_iff₀ h).mp hi

theorem abs_re_ip_le_cost_mul_best (hH : 0 < H) (ha : InWindow Z r a)
    (hc : W.Aligned H k a) : |(ip f a).re| ≤ k * best W f Z H r := by
  have hn : InWindow Z r (-a) := by simpa using ha.scale (-1)
  have hi := ip_le_cost_mul_best (f := f) hH hn hc.neg
  have he : ip f (-a) = -ip f a := by simpa using ip_real_smul f a (-1)
  rw [he,Complex.neg_re] at hi
  exact abs_le.mpr ⟨neg_le.mp hi, ip_le_cost_mul_best hH ha hc⟩

end Harmonic
end Chowla.Levels
