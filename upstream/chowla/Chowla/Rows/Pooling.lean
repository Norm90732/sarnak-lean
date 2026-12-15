module

public import Chowla.Rows.Normalized
public import Chowla.Entropy.StageBins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Averaging the suffix before evaluating the lower error

The lower code can depend on all residues. We use bounded loss, complete
periods and a coprime old weight to discard the three averaged marks.
-/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {M m H q k : ℕ} [NeZero M] {W G : ℕ → ℝ} {r : ℝ}
variable {J : Type*} [Fintype J] [DecidableEq J]
open StageBins (Label chosen prior)

private theorem err_perturb (u : Cut) (k : ℕ) (hH : 0 < H)
    (hm : m ∣ M) (hq : q ∣ M) (hc : m.Coprime q)
    (hw : Depends m W) (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hg : Depends q G) (hvar : Haar.mean M (fun n => (G n - 1)^2) ≤ r)
    {a b : Block H} (ha : One a) (hb : One b) :
    err u k (fun n => W n * G n) a b ≤ err u k W a b + 4*k*√r := by
  let F (n) := W n * |G n - 1|
  have hw' := hw.of_dvd hm
  have hg' : Depends q (fun n => G n - 1) := hg.map (· - 1)
  have hf : Depends M F := hw'.mul ((hg'.of_dvd hq).map abs)
  have hL : Haar.mean M F ≤ √r := mean_mul_abs_le M hm hq hc hw hg' hmass hvar
  let U (n) := 𝔼 i : Fin H, F (n+i.val)
  have hu : Depends M U := fun _ _ h => expect_congr rfl fun i _ => hf _ _ (h.add_right i.val)
  have hmean : Haar.mean M U ≤ √r := (mean_slide H hH hf).le.trans hL
  have hx := bdd_distance (hw'.mul (hg.of_dvd hq)).bdd ha hb
  have hy := bdd_distance hw'.bdd ha hb
  have hz := (bdd_const 4).mul hu.bdd
  refine (I_mono u k hx (hy.add hz) ?_).trans ?_
  · intro X n
    unfold distance U
    rw [mul_expect, ← expect_add_distrib]
    refine expect_le_expect fun i _ => ?_
    let x := n+i.val
    have ht := (le_abs_self _).trans (sq_test (ha X n i) (hb X n i))
    have hs : W x * (G x - 1) * (a X n i - b X n i)^2 ≤ F x * 4 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)) ht (sq_nonneg _)
        (mul_nonneg (h0 x) (abs_nonneg _))
    unfold x at hs
    linarith only [hs]
  rw [I_add _ _ hy hz, I_const_mul _ _ _ hu.bdd, I_eq_mean u k M hu]
  unfold err
  linarith only [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg k : (0:ℝ) ≤ k)]

omit [NeZero M] in
theorem top_period {ι : Type*} [Fintype ι] (w : ι → ℝ) (P : ι → ℕ)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M) (hc : ∀ i, ∀ p ∈ primes (P i), m.Coprime p) :
    ∃ q, q ∣ M ∧ m.Coprime q ∧ Depends q (fun n => ∑ i, w i * top (P i) n) := by
  let S := univ.biUnion (fun i => primes (P i))
  have hsub (i) : primes (P i) ⊆ S := fun _ h => mem_biUnion.mpr ⟨i, mem_univ _, h⟩
  refine ⟨Erase.modulus S, modulus_dvd ?_ ?_, Nat.Coprime.prod_right ?_, ?_⟩
  · intro p hp
    obtain ⟨_,_,h⟩ := mem_biUnion.mp hp
    exact (mem_primes.mp h).2
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hd i p h
  · intro p hp
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hp
    exact hc i p h
  intro x y he
  refine sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  exact top_flags _ x y fun _ hp => he.dvd_iff (Erase.dvd_modulus (hsub i hp))

private theorem mix_lower (s : J → Slot) (P : Label s → ℕ) (W : ℕ → ℝ) (x : ℕ) :
    (∑ i, prior s i * lowerW (chosen s i) W (P i) x) =
      W x + W x * (∑ i, prior s i * Fixed.A (chosen s i) x) +
        W x * (∑ i, prior s i * Fixed.V (chosen s i) x) +
        W x * (∑ i, prior s i * top (P i) x) := by
  simp only [lowerW, mul_left_comm (prior s _) (W x), ← mul_sum, mul_add,
    mul_one, sum_add_distrib, ← sum_mul, StageBins.prior_sum, one_mul]

/-- Pooled lower error. All active slot primes and top primes must be units
for the old weight. No independent sampling of the selected lower code is used. -/
theorem pooled_lower (u : Cut) {s : J → Slot} (P : Label s → ℕ)
    (hs : StageBins.Separate s) (hm : m ∣ M) (hq : StageBins.q s ∣ M)
    (hc : m.Coprime (StageBins.q s)) (hw : Depends m W)
    (h0 : ∀ n, 0 ≤ W n) (hmass : Haar.mean M W ≤ 1)
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hp : ∀ i, ∀ p ∈ primes (P i), m.Coprime p)
    (hbudget : exp (StageBins.budget s) - 1 ≤ r)
    (htop : Haar.mean M (fun n => ((∑ i, prior s i * top (P i) n)-1)^2) ≤ r)
    {Y : Obs} (hy : UnitBound Y) (hk : 0 < k) (hH : 0 < H)
    (a : Ascent.Code H) :
    (∑ i, prior s i * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a) ≤
      4 * Ascent.err u k Y W a + 12 * √r := by
  obtain ⟨q', hq', hc', ht⟩ := top_period (prior s) P hd hp
  have hA := (hs.A_density hq).depends
  have hV := (hs.V_density hq).depends
  have hw' := hw.of_dvd hm
  have hb (i) (_ : i ∈ univ) : Bdd fun _ n => lowerW (chosen s i) W (P i) n := by
    have hq₁ := (StageBins.chosen_q_dvd s i).trans hq
    have hA₁ := bdd_expect univ (fun c _ n => Fixed.U (chosen s i) c n)
      (fun c _ => ((hs.fixed i).U_density hq₁ c).depends.of_dvd hq₁ |>.bdd)
    have hV₁ := (((hs.fixed i).V_density hq₁).depends.of_dvd hq₁).bdd
    exact hw'.bdd.mul ((((bdd_const _).add hA₁).add hV₁).add ((top_flags _).depends (hd i)).bdd)
  have ha : One a.read := a.abs_le
  have hv := one_view hy H
  have h₁ := err_perturb u k hH hm hq hc hw h0 hmass hA ((hs.variance_A hq).trans hbudget) ha hv
  have h₂ := err_perturb u k hH hm hq hc hw h0 hmass hV ((hs.variance_V hq).trans hbudget) ha hv
  have h₃ := err_perturb u k hH hm hq' hc' hw h0 hmass ht htop ha hv
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  rw [mul_sum]
  simp only [mul_left_comm (k:ℝ) (prior s _)]
  have he (i) : k * Ascent.err u k Y (lowerW (chosen s i) W (P i)) a =
      err u k (lowerW (chosen s i) W (P i)) a.read (view H Y) :=
    (ascent_err u k a hy (hb i (mem_univ i))).symm
  simp_rw [he]
  rw [← err_weighted u k univ (prior s)
    (Ω := fun i => lowerW (chosen s i) W (P i)) hb ha hv, funext (mix_lower s P W)]
  have hW := hw'.bdd
  have hWA := (hw'.mul (hA.of_dvd hq)).bdd
  have hWV := (hw'.mul (hV.of_dvd hq)).bdd
  have hWt := (hw'.mul (ht.of_dvd hq')).bdd
  let A := fun n => W n * ∑ i, prior s i * Fixed.A (chosen s i) n
  let V := fun n => W n * ∑ i, prior s i * Fixed.V (chosen s i) n
  let Z := fun n => W n * ∑ i, prior s i * top (P i) n
  rw [err_add u k (W := fun n => W n + A n + V n) (Z := Z)
      ((hW.add hWA).add hWV) hWt ha hv,
    err_add u k (W := fun n => W n + A n) (Z := V) (hW.add hWA) hWV ha hv,
    err_add u k (W := W) (Z := A) hW hWA ha hv]
  unfold A V Z
  linarith only [h₁,h₂,h₃,ascent_err u k a hy hW]

end Chowla.Rows
