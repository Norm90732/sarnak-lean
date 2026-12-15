module

public import Chowla.Rows.Single
public import Chowla.Entropy.Period

/-! # Row products over many primes

One prime is averaged out at a time by CRT translations. No independence
is needed between positions, or between tests picked at different rows.
-/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

variable {ι : Type*} {M p : ℕ} {S : Finset ℕ} {f : ℕ → ℝ}

theorem Flags.depends (hf : Flags S f) (hd : ∀ p ∈ S, p ∣ M) : Depends M f :=
  fun _ _ h => hf _ _ fun p hp => h.dvd_iff (hd p hp)

theorem Flags.modulus (hf : Flags S f) : Depends (Erase.modulus S) f :=
  fun _ _ h => hf _ _ fun _ hp => h.dvd_iff (Erase.dvd_modulus hp)

private def rep (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :=
  (Nat.chineseRemainder hc b x).val

private theorem rep_old {q : ℕ} (hc : p.Coprime (Erase.modulus S))
    (hq : q ∈ S) (b x : ℕ) : q ∣ rep hc b x ↔ q ∣ x :=
  (Nat.chineseRemainder hc b x).prop.2.dvd_iff (Erase.dvd_modulus hq)

private theorem rep_new (hc : p.Coprime (Erase.modulus S)) (b x : ℕ) :
    p ∣ rep hc b x ↔ p ∣ b :=
  (Nat.chineseRemainder hc b x).prop.1.dvd_iff (dvd_refl _)

private def omitFlag (hc : p.Coprime (Erase.modulus S)) (f : ℕ → ℝ) (x : ℕ) : ℝ :=
  f (rep hc 1 x) + (f (rep hc 0 x) - f (rep hc 1 x))/p

private theorem omit_flags (hc : p.Coprime (Erase.modulus S))
    (hf : Flags (insert p S) f) : Flags S (omitFlag hc f) := by
  intro x y h
  have hh (b : ℕ) : f (rep hc b x) = f (rep hc b y) := by
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [rep_new, rep_new]
    · rw [rep_old hc hq, rep_old hc hq, h q hq]
  unfold omitFlag
  rw [hh, hh]

private theorem rep_shift (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x j : ℕ) :
    f (x + rep hc 1 0 * j) =
      if p ∣ x+j then f (rep hc 0 x) else f (rep hc 1 x) := by
  have he : p ∣ x + rep hc 1 0 * j ↔ p ∣ x + j := by
    have h := (((Nat.chineseRemainder hc 1 0).prop.1.mul_right j).add_left x)
    rw [one_mul] at h
    exact h.dvd_iff (dvd_refl _)
  have hold (q : ℕ) (hq : q ∈ S) (b : ℕ) :
      q ∣ x + rep hc 1 0 * j ↔ q ∣ rep hc b x := by
    rw [rep_old hc hq]
    exact Nat.dvd_add_left (dvd_mul_of_dvd_left ((rep_old hc hq _ _).mpr (dvd_zero q)) j)
  split
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha]
    exact hold _ hq _
  · rename_i ha
    refine hf _ _ fun q hq => ?_
    rcases mem_insert.mp hq with rfl | hq
    · rw [he, rep_new]
      simp [ha, show q ≠ 1 by omega]
    exact hold _ hq _

private theorem omit_expect (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hf : Flags (insert p S) f) (x : ℕ) :
    omitFlag hc f x = 𝔼 j ∈ range p, f (x + rep hc 1 0 * j) := by
  have he (j : ℕ) : f (x + rep hc 1 0 * j) =
      f (rep hc 1 x) + (if p ∣ x+j then f (rep hc 0 x) - f (rep hc 1 x) else 0) := by
    rw [rep_shift hc hp hf]
    split <;> simp
  simp_rw [he]
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr (by omega)),
    mean_hit (by omega : 0 < p)]
  rfl

private theorem translate_average (M : ℕ) [NeZero M]
    (hf : Depends M f) (d : ℕ) (hp : 0 < p) :
    Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) = Haar.mean M f := by
  rw [show Haar.mean M (fun x => 𝔼 j ∈ range p, f (x + d * j)) =
      𝔼 j ∈ range p, Haar.mean M (fun x => f (x + d * j)) from expect_comm univ (range p) (fun z : ZMod M => fun j => f (z.val+d*j))]
  simp only [mean_shift M hf, expect_const (nonempty_range_iff.mpr hp.ne')]

private theorem omit_mean (M : ℕ) [NeZero M] (hc : p.Coprime (Erase.modulus S))
    (hp : 8 ≤ p) (hd : ∀ q ∈ insert p S, q ∣ M) (hf : Flags (insert p S) f) :
    Haar.mean M (omitFlag hc f) = Haar.mean M f := by
  rw [funext (omit_expect hc hp hf)]
  exact translate_average M (hf.depends hd) _ (by omega)

private theorem omit_bounds (hc : p.Coprime (Erase.modulus S)) (hp : 8 ≤ p)
    (hf : Flags (insert p S) f) (hb : ∀ x, 1/2 ≤ f x ∧ f x ≤ 2) (x : ℕ) :
    1/2 ≤ omitFlag hc f x ∧ omitFlag hc f x ≤ 2 := by
  rw [omit_expect hc hp hf]
  have hn : (range p).Nonempty := nonempty_range_iff.mpr (by omega)
  constructor
  · exact (expect_const hn _).symm.le.trans (expect_le_expect fun _ _ => (hb _).1)
  · exact (expect_le_expect fun _ _ => (hb _).2).trans (expect_const hn _).le

/-- Upper bound for a product along sites distinct modulo all contributing primes. -/
theorem product_moment (M : ℕ) [NeZero M] (s : Finset ι) (v : ι → ℕ)
    (S : Finset ℕ) (hp : ∀ p ∈ S, p.Prime) (hl : ∀ p ∈ S, 8 ≤ p)
    (hd : ∀ p ∈ S, p ∣ M)
    (hu : ∀ p ∈ S, ∀ j, ∀ i ∈ s, p ∣ v i+j → ∀ k ∈ s, p ∣ v k+j → k = i)
    (F : ι → ℕ → ℝ) (hf : ∀ i ∈ s, Flags S (F i))
    (hb : ∀ i ∈ s, ∀ x, 1/2 ≤ F i x ∧ F i x ≤ 2) :
    Haar.mean M (fun n => ∏ i ∈ s, F i (n + v i)) ≤
      exp (s.card * ∑ p ∈ S, 18/(p : ℝ)^2) * ∏ i ∈ s, Haar.mean M (F i) := by
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have he (i) (hi : i ∈ s) (n) : F i n = Haar.mean M (F i) := by
      have hh : F i = fun _ => F i n :=
        funext fun x => hf i hi x n (by simp)
      exact (congrArg (Haar.mean M) hh).trans (mean_const _ _) |>.symm
    have eq (n) : (∏ i ∈ s, F i (n + v i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => he i hi _
    simp only [eq, sum_empty, mul_zero, exp_zero, one_mul, mean_const, le_refl]
  | @insert p S hps ih =>
    have hp8 := hl p (mem_insert_self _ _)
    have hc : p.Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    let G (i) := omitFlag hc (F i)
    have hg (i) (hi : i ∈ s) : Flags S (G i) := omit_flags hc (hf i hi)
    have hgb (i) (hi : i ∈ s) := omit_bounds hc hp8 (hf i hi) (hb i hi)
    have hstep := ih (fun _ h => hp _ (mem_insert_of_mem h))
      (fun _ h => hl _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h))
      (fun _ h => hu _ (mem_insert_of_mem h)) G hg hgb
    have hmean : (∏ i ∈ s, Haar.mean M (G i)) = ∏ i ∈ s, Haar.mean M (F i) :=
      prod_congr rfl fun i hi => omit_mean M hc hp8 hd (hf i hi)
    rw [hmean] at hstep
    have hm : Depends M (fun n => ∏ i ∈ s, F i (n + v i)) :=
      fun x y h => prod_congr rfl fun i hi => (hf i hi).depends hd _ _ (h.add_right _)
    let d := rep hc 1 0
    let C := exp (s.card * (18/(p:ℝ)^2))
    have hx (n) : (𝔼 j ∈ range p, ∏ i ∈ s, F i (n+d*j+v i)) ≤
        C * ∏ i ∈ s, G i (n + v i) := by
      have he (j) : (∏ i ∈ s, F i (n+d*j+v i)) =
          ∏ i ∈ s, if p ∣ n+v i+j then F i (rep hc 0 (n+v i)) else F i (rep hc 1 (n+v i)) := by
        refine prod_congr rfl fun i hi => ?_
        rw [Nat.add_right_comm]
        exact rep_shift hc hp8 (hf i hi) _ _
      simp_rw [he]
      refine single_moment hp8 (fun i => n+v i) ?_
        (fun i => F i (rep hc 0 (n+v i))) (fun i => F i (rep hc 1 (n+v i)))
        (fun i hi => hb i hi _) (fun i hi => hb i hi _)
      intro j i hi hei k hk hek
      exact hu p (mem_insert_self _ _) (n+j) i hi (by simpa [add_assoc, add_comm, add_left_comm] using hei)
        k hk (by simpa [add_assoc, add_comm, add_left_comm] using hek)
    rw [← translate_average M hm d (by omega : 0 < p)]
    apply le_trans (mean_mono M hx)
    rw [mean_const_mul]
    apply le_trans (mul_le_mul_of_nonneg_left hstep (exp_pos _).le)
    rw [← mul_assoc, ← exp_add, sum_insert hps, mul_add]

end Chowla.Rows
