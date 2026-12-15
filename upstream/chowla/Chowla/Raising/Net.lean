module

public import Chowla.Raising.Empirical

/-! # Uniform approximation of a block by a finite dictionary of scaled words -/

@[expose] public section
noncomputable section
open Finset
open Real (exp log)
open scoped Classical

namespace Chowla.Raise

open Levels Empirical

/-- The mesh obtained by averaging `n` waves approximated with tolerance `η`.
The parameter `t` is the exponential moment parameter. -/
def netError (h n : ℕ) (K η t : ℝ) : ℝ :=
  2 * K * (η + 9 * t + log (4 * h) / (n * t))

variable {h n : ℕ} {W : Waves} {K η t L : ℝ}

namespace Empirical

variable {D : Finset Word} {a : Word}

def sample (K : ℝ) (f : Fin n → D) : Word :=
  (K / n) • ∑ i, (f i).val

lemma sample_scaled (hn : 0 < n) (hmem : ∀ d ∈ D, d ∈ W.atoms) (K : ℝ) (f : Fin n → D) :
    W.Scaled K (sample K f) := by
  have hs := scaled_sum (W := W) (k := fun _ => (1:ℝ)) (f := fun i => (f i).val)
    univ (fun _ _ => zero_le_one) (fun i _ => Waves.Scaled.atom (hmem _ (f i).property))
  have ht := hs.scale (K / n)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    div_mul_cancel₀ _ hn', sample] using ht

lemma sample_sub (hn : 0 < n) (K : ℝ) (f : Fin n → D) (a : Word) :
    sample K f - K • a = (K / n : ℝ) • ∑ i, ((f i).val - a) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, div_mul_cancel₀ _ hn']
  rfl

lemma sample_error (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K) (ht : 0 < t)
    (f : Fin n → D) (hf : potential h t (∑ i, ((f i).val - a)) ≤
      (4 * (h : ℝ)) * exp (n * (t*η + 9*t^2))) (i : ℕ) (hi : i < h) :
    ‖sample K f i - (K • a) i‖ ≤ netError h n K η t := by
  let v := ∑ i, ((f i).val - a)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hh' : (0 : ℝ) < 4 * h := by positivity
  have hb (j : Axis h) :
      axis j v ≤ n * (η + 9 * t + log (4 * h) / (n * t)) := by
    have hj : exp (t * axis j v) ≤ (4 * (h:ℝ)) * exp (n * (t*η + 9*t^2)) :=
      (single_le_sum (f := fun k : Axis h => exp (t * axis k v))
        (fun _ _ => (Real.exp_pos _).le) (mem_univ j)).trans hf
    have hz := Real.log_le_log (Real.exp_pos _) hj
    rw [Real.log_exp, Real.log_mul hh'.ne' (Real.exp_pos _).ne', Real.log_exp] at hz
    apply le_of_mul_le_mul_left _ ht
    refine hz.trans_eq ?_
    field_simp
    ring
  have hi' := norm_le_of_axes hb (⟨i,hi⟩ : Fin h)
  change ‖(sample K f - K • a) i‖ ≤ _
  rw [sample_sub hn, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hi' (div_nonneg hK hn'.le)).trans_eq ?_
  unfold netError
  calc
    _ = (K / n * n) * (2 * (η + 9 * t + log (4 * h) / (n * t))) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ hn'.ne']; ring

end Empirical

/-- The logarithmic dictionary size grows by just the sample count. -/
theorem AtomNet.hull (hnet : AtomNet W h η L) (hh : 0 < h) (hn : 0 < n) (hK : 0 ≤ K)
    (ht : 0 < t) (ht' : t ≤ 1/3) :
    HullNet W h K (netError h n K η t) (n * L) := by
  obtain ⟨D,hD,hcard,hmem,hclose⟩ := hnet
  let : Nonempty D := hD.coe_sort
  let T := (univ : Finset (Fin n → D)).image (sample K)
  have hT : T.Nonempty := univ_nonempty.image _
  refine ⟨T, hT, ?_, ?_, ?_⟩
  · have hc : T.card ≤ D.card ^ n := by
      simpa [Fintype.card_fun] using
        (card_image_le (s := (univ : Finset (Fin n → D))) (f := sample K))
    have ht : (0 : ℝ) < T.card := by exact_mod_cast card_pos.mpr hT
    have hl : log T.card ≤ log ((D.card : ℝ) ^ n) :=
      Real.log_le_log ht (by exact_mod_cast hc)
    rw [Real.log_pow] at hl
    exact hl.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
  · intro d hd
    obtain ⟨f,_,rfl⟩ := mem_image.mp hd
    exact sample_scaled hn hmem K f
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨f,hf⟩ := empirical hD hmem hclose ha ht.le ht' n
    exact ⟨_, mem_image_of_mem (sample K) (mem_univ f), sample_error hh hn hK ht f hf⟩

end Chowla.Raise

