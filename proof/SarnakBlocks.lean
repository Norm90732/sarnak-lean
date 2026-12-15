import Mathlib

/-!
# Three sufficient conditions for Sarnak's Möbius disjointness conjecture

This file proves the full complex Cesàro conclusion under any of three
explicit arithmetic hypotheses. Only the third route is used in the combined proof.

* sarnak_of_concentration accepts a weighted block estimate, with one shared
  error allowance for exceptional starting positions.
* sarnak_of_overlap uses a scalar estimate on pairs of Möbius blocks.
* sarnak_of_even_correlations assumes vanishing Cesàro correlations for all
  nonempty even sets of distinct shifts. No repeated shifts are required.

The covering and sliding estimates are unconditional. The block method follows
Sarnak's argument as presented by Terence Tao, 14 October 2012.
https://terrytao.wordpress.com/2012/10/14/the-chowla-conjecture-and-the-sarnak-conjecture/

Developed for Left to Solve, wp-sarnak-conjecture, by Norm90732 using Codex.
Updated to Lean 4.35.0 and Mathlib 56a00585 for the combined proof. Apache-2.0.
-/

namespace SarnakBlocks

open Filter Topology ArithmeticFunction

private lemma abs_product_le_one {a b : ℝ} (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) :
    a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

/-- At each positive tolerance and rate, sufficiently long orbit segments admit a
finite set of representative orbits whose cardinality grows below this rate. -/
def OrbitCover : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 → ∀ (g : X → ℝ), Continuous g →
    ∀ ε d : ℝ, 0 < ε → 0 < d →
    ∀ᶠ H : ℕ in atTop, ∃ C : Finset X, (C.card : ℝ) ≤ Real.exp (d * H) ∧
      ∀ y : X, ∃ z ∈ C, ∀ i < H, |g (T^[i] y) - g (T^[i] z)| ≤ ε

/-- Weighted Möbius block concentration with a common error budget.
At arbitrarily large fixed lengths H we may discard, for example, εN bad starts
by setting b N n to H there. The budget must be chosen before the weights.
The eventual threshold for N may depend on the weights. -/
def Concentration : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    ∃ b : ℕ → ℕ → ℝ, (∀ N n, 0 ≤ b N n) ∧
      (∀ᶠ N : ℕ in atTop, ∑ n ∈ Finset.range N, b N n ≤ ε * N * H) ∧
      ∀ w : ℕ → ℝ, (∀ i < H, |w i| ≤ 1) → ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.range N, max 0
          (|∑ i ∈ Finset.range H, (moebius (n + 1 + i) : ℝ) * w i| - ε * H - b N n))
          ≤ ε * N * H / Real.exp (d * H)

lemma orbit_cover (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X)
    (hT : Continuous T) (ht : Dynamics.coverEntropy T Set.univ = 0)
    (g : X → ℝ) (hg : Continuous g) (ε d : ℝ) (he : 0 < ε) (hd : 0 < d) :
    ∀ᶠ H : ℕ in Filter.atTop, ∃ C : Finset X, (C.card : ℝ) ≤ Real.exp (d * H) ∧
      ∀ y : X, ∃ z ∈ C, ∀ i < H, |g (T^[i] y) - g (T^[i] z)| ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) ε he
  let U := {p : X × X | dist p.1 p.2 < δ}
  have hU : U ∈ uniformity X := Metric.uniformity_basis_dist.mem_of_mem hδ
  have hsmall : ExpGrowth.expGrowthSup
      (fun H ↦ (Dynamics.coverMincard T Set.univ U H).toENNReal) < (d : EReal) :=
    (Dynamics.coverEntropyEntourage_le_coverEntropy T Set.univ hU).trans_lt
      (ht.trans_lt (EReal.coe_pos.mpr hd))
  filter_upwards [ExpGrowth.eventually_le_exp hsmall] with H hH
  obtain ⟨C, hC, hcard⟩ := (Dynamics.coverMincard_finite_iff T Set.univ U H).mp
    (Dynamics.coverMincard_finite_of_isCompact_uniformContinuous isCompact_univ
      (CompactSpace.uniformContinuous_of_continuous hT) hU H)
  refine ⟨C, ?_, ?_⟩
  · change (Dynamics.coverMincard T Set.univ U H).toENNReal ≤ EReal.exp (d * (H : EReal)) at hH
    rw [← hcard, ENat.toENNReal_coe, ← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at hH
    simpa only [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hH
  · intro y
    obtain ⟨z, hz, hyz⟩ := hC (Set.mem_univ y)
    refine ⟨z, hz, fun i hi ↦ ?_⟩
    have hd' : dist (T^[i] y) (T^[i] z) < δ := Dynamics.mem_dynEntourage.mp hyz i hi
    simpa only [Real.dist_eq] using (hclose hd').le

lemma shift_bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (N i : ℕ) :
    |(∑ n ∈ Finset.range N, a (n+i)) - ∑ n ∈ Finset.range N, a n| ≤ 2 * (i : ℝ) := by
  have h := Finset.sum_range_add a i N
  rw [Nat.add_comm i N, Finset.sum_range_add a N i] at h
  have heq : (∑ n ∈ Finset.range N, a (n+i)) - ∑ n ∈ Finset.range N, a n =
      ∑ j ∈ Finset.range i, (a (N+j) - a j) := by
    simp only [Nat.add_comm _ i, Finset.sum_sub_distrib]
    linarith only [h]
  rw [heq]
  calc
    _ ≤ ∑ j ∈ Finset.range i, |a (N+j) - a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range i, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      exact (abs_sub _ _).trans ((add_le_add (ha _) (ha _)).trans (by norm_num))
    _ = _ := by simp [mul_comm]

lemma slide_bound (a : ℕ → ℝ) (ha : ∀ n, |a n| ≤ 1) (N H : ℕ) :
    (H : ℝ) * |∑ n ∈ Finset.range N, a n| ≤
      (∑ n ∈ Finset.range N, |∑ i ∈ Finset.range H, a (n+i)|) + 2 * (H : ℝ) * H := by
  let S := ∑ n ∈ Finset.range N, a n
  let B := ∑ n ∈ Finset.range N, ∑ i ∈ Finset.range H, a (n+i)
  have heq : B - (H : ℝ) * S =
      ∑ i ∈ Finset.range H, ((∑ n ∈ Finset.range N, a (n+i)) - S) := by
    unfold B
    rw [Finset.sum_comm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have herr : |B - (H : ℝ) * S| ≤ 2 * (H : ℝ) * H := by
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range H, 2 * (H : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' : (i : ℝ) ≤ H := by exact_mod_cast (Finset.mem_range.mp hi).le
        exact (shift_bound a ha N i).trans (by gcongr)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  calc
    (H : ℝ) * |S| = |B - (B - (H : ℝ) * S)| := by
      rw [sub_sub_cancel, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ H by positivity)]
    _ ≤ |B| + |B - (H : ℝ) * S| := abs_sub _ _
    _ ≤ _ := add_le_add (Finset.abs_sum_le_sum_abs _ _) herr

/-- Cost of using an orbit representative on one moving block. -/
lemma block_approx {X : Type} (T : X → X) (g : X → ℝ) (x z : X) (n H : ℕ) (ε : ℝ)
    (hc : ∀ i < H, |g (T^[i] (T^[n+1] x)) - g (T^[i] z)| ≤ ε) :
    |∑ i ∈ Finset.range H, (moebius (n + i + 1) : ℝ) * g (T^[n+i+1] x)| ≤
    |∑ i ∈ Finset.range H, (moebius (n + 1 + i) : ℝ) * g (T^[i] z)| + ε * H := by
  let u (i : ℕ) := (moebius (n + i + 1) : ℝ) * g (T^[n+i+1] x)
  let v (i : ℕ) := (moebius (n + 1 + i) : ℝ) * g (T^[i] z)
  have herr : |(∑ i ∈ Finset.range H, u i) - ∑ i ∈ Finset.range H, v i| ≤ ε * H := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range H, ε := by
        refine Finset.sum_le_sum fun i hi => ?_
        dsimp only [u, v]
        rw [show n + i + 1 = n + 1 + i by omega, ← mul_sub, abs_mul]
        have hm := show |(moebius (n + 1 + i) : ℝ)| ≤ 1 by
          exact_mod_cast (abs_moebius_le_one (n := n + 1 + i))
        refine (mul_le_of_le_one_left (abs_nonneg _) hm).trans ?_
        rw [Nat.add_comm (n + 1) i, Function.iterate_add_apply]
        exact hc i (Finset.mem_range.mp hi)
      _ = ε * H := by simp [mul_comm]
  exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans herr))

/-- Charge the excess for a selected representative to the sum over the whole
cover. The same per-start budget b is paid only once. -/
lemma charge_cover {X : Type} (C : Finset X) (N H : ℕ) (ε d : ℝ)
    (he : 0 < ε) (hc : (C.card : ℝ) ≤ Real.exp (d * H))
    (b v : ℕ → ℝ) (s : X → ℕ → ℝ)
    (hb : ∑ n ∈ Finset.range N, b n ≤ ε * N * H)
    (hs : ∀ z ∈ C, ∑ n ∈ Finset.range N, max 0 (s z n - ε * H - b n) ≤
      ε * N * H / Real.exp (d * H))
    (hv : ∀ n, ∃ z ∈ C, v n ≤ s z n + ε * H) :
    ∑ n ∈ Finset.range N, v n ≤ 4 * ε * N * H := by
  let r (z : X) (n : ℕ) := max 0 (s z n - ε * H - b n)
  have htotal : (∑ n ∈ Finset.range N, ∑ z ∈ C, r z n) ≤ ε * N * H := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _z ∈ C, ε * N * H / Real.exp (d * H) := Finset.sum_le_sum hs
      _ = (C.card : ℝ) * (ε * N * H / Real.exp (d * H)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (d * H) * (ε * N * H / Real.exp (d * H)) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ε * N * H := by rw [mul_div_cancel₀ _ (Real.exp_pos _).ne']
  calc
    _ ≤ ∑ n ∈ Finset.range N, (2 * ε * H + b n + ∑ z ∈ C, r z n) := by
      refine Finset.sum_le_sum fun n _ => ?_
      obtain ⟨z, hz, hz'⟩ := hv n
      have hle : s z n - ε * H - b n ≤ ∑ j ∈ C, r j n :=
        (le_max_right 0 _).trans (Finset.single_le_sum
          (f := fun j => r j n) (fun j _ => le_max_left _ _) hz)
      linarith only [hz', hle]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      linarith only [hb, htotal]

lemma sum_one_to_N (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  have h : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
    ext n
    simp
  rw [h, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun n _ => congrArg f (Nat.add_comm 1 n)

/-- A large collection of blocks aligned with the same bounded vector
forces a large sum of pairwise overlaps. The signs allow both directions
of alignment. -/
lemma overlap_control (N H : ℕ) (a : ℕ → ℕ → ℝ) (w : ℕ → ℝ)
    (hw : ∀ i < H, |w i| ≤ 1) (e : ℝ) (he : 0 < e)
    (S : Finset ℕ) (hS : S ⊆ Finset.range N)
    (hb : ∀ n ∈ S, e * H ≤ |∑ i ∈ Finset.range H, a n i * w i|) :
    e^2 / 2 * H * (S.card : ℝ)^2 ≤ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
      max 0 (|∑ i ∈ Finset.range H, a n i * a m i| - e^2 / 2 * H) := by
  let D (n : ℕ) := ∑ i ∈ Finset.range H, a n i * w i
  let σ (n : ℕ) : ℝ := if 0 ≤ D n then 1 else -1
  let b (i : ℕ) := ∑ n ∈ S, σ n * a n i
  let r := e * (S.card : ℝ)
  have hr : 0 ≤ r := by unfold r; positivity
  have hσ (n : ℕ) : |σ n| = 1 := by unfold σ; split <;> simp
  have hD (n : ℕ) : σ n * D n = |D n| := by
    unfold σ
    split
    · next h => rw [one_mul, abs_of_nonneg h]
    · next h => rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hdot : r * H ≤ ∑ i ∈ Finset.range H, b i * w i := by
    calc
      r * H = ∑ _n ∈ S, e * (H : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul, r]
        ring
      _ ≤ ∑ n ∈ S, |D n| := Finset.sum_le_sum hb
      _ = ∑ i ∈ Finset.range H, b i * w i := by
        simp only [← hD, D, b, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
  have hsq : r^2 * H ≤ ∑ i ∈ Finset.range H, (b i)^2 := by
    have hu : ∑ i ∈ Finset.range H, (2 * r * (b i * w i) - r^2) ≤
        ∑ i ∈ Finset.range H, (b i)^2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := abs_le.mp (hw i (Finset.mem_range.mp hi))
      have hw' : 0 ≤ 1 - (w i)^2 := by nlinarith [hi'.1, hi'.2]
      nlinarith only [sq_nonneg (b i - r * w i), mul_nonneg (sq_nonneg r) hw']
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hu
    nlinarith only [hu, mul_le_mul_of_nonneg_left hdot hr]
  let A (n m : ℕ) := ∑ i ∈ Finset.range H, a n i * a m i
  let q := e^2 / 2 * H
  let E (n m : ℕ) := max 0 (|A n m| - q)
  have hupper : (∑ i ∈ Finset.range H, (b i)^2) ≤
      ∑ n ∈ S, ∑ m ∈ S, (E n m + q) := by
    simp only [b, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun m _ => ?_
    calc
      _ = (σ n * σ m) * A n m := by
        unfold A
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ |(σ n * σ m) * A n m| := le_abs_self _
      _ = |A n m| := by simp only [abs_mul, hσ, one_mul]
      _ ≤ E n m + q := sub_le_iff_le_add.mp (le_max_right _ _)
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hupper
  have hext : (∑ n ∈ S, ∑ m ∈ S, E n m) ≤
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, E n m := by
    have hnn (n m : ℕ) : 0 ≤ E n m := le_max_left _ _
    apply le_trans (b := ∑ n ∈ S, ∑ m ∈ Finset.range N, E n m)
    · exact Finset.sum_le_sum fun n _ =>
        Finset.sum_le_sum_of_subset_of_nonneg hS fun m _ _ => hnn n m
    · exact Finset.sum_le_sum_of_subset_of_nonneg hS fun n _ _ =>
        Finset.sum_nonneg fun m _ => hnn n m
  refine le_trans ?_ hext
  unfold r at hsq
  unfold q at hupper
  linarith only [hsq, hupper]

/-- A test using only one scalar double sum for each H and N.
It has no quantification over weights, orbit segments, or exceptional sets.
The two starting positions n and m vary independently. This estimate is open. -/
def OverlapDecay : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    ∀ᶠ N : ℕ in atTop,
      (∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, max 0
        (|∑ i ∈ Finset.range H,
          (moebius (n+1+i) : ℝ) * (moebius (m+1+i) : ℝ)| - ε^2 / 2 * H))
        ≤ ε^2 / 2 * H * (ε * N / Real.exp (d * H))^2

theorem concentration_of_overlap (hov : OverlapDecay) : Concentration := by
  classical
  intro ε he hsmall
  obtain ⟨d, hd, hlen⟩ := hov ε he hsmall
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨H, hH, hlim⟩ := hlen (max M 1)
  have hpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  refine ⟨H, by omega, fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
  · exact Eventually.of_forall fun N => by simp only [Finset.sum_const_zero]; positivity
  intro w hw
  filter_upwards [hlim] with N hN
  let a (n i : ℕ) : ℝ := moebius (n+1+i)
  let f (n : ℕ) := |∑ i ∈ Finset.range H, a n i * w i|
  let S := (Finset.range N).filter (fun n => ε * H ≤ f n)
  have hf (n : ℕ) : f n ≤ H := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ Finset.range H, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul]
        unfold a
        exact abs_product_le_one (by exact_mod_cast (abs_moebius_le_one (n := n+1+i)))
          (abs_nonneg _) (hw i (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hc : (S.card : ℝ) ≤ ε * N / Real.exp (d * H) := by
    have h := overlap_control N H a w hw ε he S (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    have hs := le_of_mul_le_mul_left (h.trans hN) (by positivity : 0 < ε^2 / 2 * H)
    exact le_of_sq_le_sq hs (by positivity)
  simp only [sub_zero]
  change (∑ n ∈ Finset.range N, max 0 (f n - ε * H)) ≤ _
  calc
    _ ≤ ∑ n ∈ Finset.range N, if ε * H ≤ f n then (H : ℝ) else 0 := by
      refine Finset.sum_le_sum fun n _ => ?_
      split
      · exact max_le hpos.le ((sub_le_self _ (by positivity)).trans (hf n))
      · exact max_le le_rfl (sub_nonpos.mpr (by linarith))
    _ = (S.card : ℝ) * H := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (ε * N / Real.exp (d * H)) * H := mul_le_mul_of_nonneg_right hc hpos.le
    _ = _ := by ring

/-- The exponential lower bound used in both products. -/
lemma product_log_bound {s : ℝ} (hs : |s| ≤ 1 / 2) :
    Real.exp (s - s ^ 2) ≤ 1 + s := by
  have hp : 0 < 1 + s := by linarith [(abs_le.mp hs).1]
  have h := Complex.norm_log_one_add_sub_self_le (z := (s : ℂ))
    (by rw [Complex.norm_real, Real.norm_eq_abs]; linarith)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_log hp.le,
    ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
  have hi : (1 - |s|)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - |s|)).mpr (by linarith)
  have hl : s - s ^ 2 ≤ Real.log (1 + s) := by
    linarith [(abs_le.mp h).1, mul_le_mul_of_nonneg_left hi (sq_nonneg s)]
  exact (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)

lemma product_exp_bound (H : ℕ) (a : ℕ → ℝ) (ha : ∀ i < H, |a i| ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    Real.exp (ε / 2 * (∑ i ∈ Finset.range H, a i) - ε ^ 2 / 4 * H) ≤
      ∏ i ∈ Finset.range H, (1 + ε / 2 * a i) := by
  have hsum : ε / 2 * (∑ i ∈ Finset.range H, a i) - ε ^ 2 / 4 * H =
      ∑ i ∈ Finset.range H, (ε / 2 * a i - ε ^ 2 / 4) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum, Real.exp_sum]
  apply Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
  intro i hi
  have hs : |ε / 2 * a i| ≤ ε / 2 := by
    rw [abs_mul, abs_of_pos (half_pos he)]
    exact mul_le_of_le_one_right (half_pos he).le (ha i (Finset.mem_range.mp hi))
  have hs' := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  apply le_trans _ (product_log_bound (hs.trans (by linarith)))
  exact Real.exp_le_exp.mpr (by linarith)

lemma product_excess_bound (H : ℕ) (a : ℕ → ℝ) (ha : ∀ i < H, |a i| ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    max 0 (|∑ i ∈ Finset.range H, a i| - ε * H) ≤
      (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H) *
        ((∏ i ∈ Finset.range H, (1 + ε / 2 * a i)) +
          (∏ i ∈ Finset.range H, (1 - ε / 2 * a i))) := by
  have hp := product_exp_bound H a ha ε he he'
  have hm := product_exp_bound H (fun i => -a i)
    (fun i hi => by rw [abs_neg]; exact ha i hi) ε he he'
  simp only [Finset.sum_neg_distrib, mul_neg, ← sub_eq_add_neg] at hm
  have hboth : Real.exp (ε / 2 * |∑ i ∈ Finset.range H, a i| - ε ^ 2 / 4 * H) ≤
      (∏ i ∈ Finset.range H, (1 + ε / 2 * a i)) +
        (∏ i ∈ Finset.range H, (1 - ε / 2 * a i)) := by
    rcases le_total 0 (∑ i ∈ Finset.range H, a i) with h|h
    · rw [abs_of_nonneg h]
      exact hp.trans (le_add_of_nonneg_right ((Real.exp_pos _).le.trans hm))
    · rw [abs_of_nonpos h, mul_neg]
      exact hm.trans (le_add_of_nonneg_left ((Real.exp_pos _).le.trans hp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hboth (by positivity :
    0 ≤ (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H)))
  rw [mul_assoc, ← Real.exp_add]
  apply max_le (by positivity)
  rcases le_total (|∑ i ∈ Finset.range H, a i|) (ε * H) with h|h
  · exact (sub_nonpos.mpr h).trans (by positivity)
  have hs : |∑ i ∈ Finset.range H, a i| ≤ (H : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simpa using (Finset.sum_le_card_nsmul (Finset.range H) (fun i => |a i|) 1
      (fun i hi => ha i (Finset.mem_range.mp hi)))
  refine (sub_le_self _ (by positivity : 0 ≤ ε * H)).trans (hs.trans ?_)
  apply le_mul_of_one_le_right (by positivity)
  apply Real.one_le_exp_iff.mpr
  linarith [mul_le_mul_of_nonneg_left h he.le]

lemma moebius_product_excess_bound (H n : ℕ) (w : ℕ → ℝ) (hw : ∀ i < H, |w i| ≤ 1)
    (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    max 0 (|∑ i ∈ Finset.range H, (moebius (n + 1 + i) : ℝ) * w i| - ε * H) ≤
      (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H) *
        ((∏ i ∈ Finset.range H, (1 + ε / 2 * (moebius (n + 1 + i) : ℝ) * w i)) +
          (∏ i ∈ Finset.range H, (1 - ε / 2 * (moebius (n + 1 + i) : ℝ) * w i))) := by
  have h : ∀ i < H, |(moebius (n + 1 + i) : ℝ) * w i| ≤ 1 := by
    intro i hi
    rw [abs_mul]
    exact abs_product_le_one (by exact_mod_cast (abs_moebius_le_one (n := n + 1 + i)))
      (abs_nonneg _) (hw i hi)
  simpa only [mul_assoc] using
    product_excess_bound H (fun i => (moebius (n + 1 + i) : ℝ) * w i) h ε he he'

lemma even_product_mean (a : ℕ → ℝ)
    (hc : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
      Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, ∏ i ∈ s, a (n+i)) / (N : ℝ))
        atTop (𝓝 0)) (H : ℕ) (t : ℝ) (w : ℕ → ℝ) :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N,
      ((∏ i ∈ Finset.range H, (1+t*a (n+i)*w i)) +
        (∏ i ∈ Finset.range H, (1-t*a (n+i)*w i)))) / (N : ℝ)) atTop (𝓝 2) := by
  let c (s : Finset ℕ) := (1 + (-1 : ℝ) ^ s.card) * ∏ i ∈ s, t * w i
  let M (s : Finset ℕ) (N : ℕ) :=
    (∑ n ∈ Finset.range N, ∏ i ∈ s, a (n+i)) / (N : ℝ)
  have heach (s : Finset ℕ) : Tendsto (fun N => c s * M s N) atTop
      (𝓝 (if s = ∅ then (2 : ℝ) else 0)) := by
    by_cases hs : s = ∅
    · subst s
      rw [ite_eq_left rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [M, c, hN', one_add_one_eq_two]
    · rw [ite_eq_right hs]
      by_cases he : Even s.card
      · simpa only [M, mul_zero] using
          (hc s (Finset.nonempty_iff_ne_empty.mpr hs) he).const_mul (c s)
      · simp [c, neg_one_pow_eq_ite, he]
  have hlim := tendsto_finsetSum (Finset.range H).powerset (fun s _ => heach s)
  have htwo : (∑ s ∈ (Finset.range H).powerset, if s = ∅ then (2 : ℝ) else 0) = 2 := by
    simp
  rw [htwo] at hlim
  refine hlim.congr' (Eventually.of_forall fun N => ?_)
  simp only [M, ← mul_div_assoc, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [sub_eq_add_neg, Finset.prod_one_add, Finset.prod_neg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [c, Finset.prod_mul_distrib]
  ring

lemma concentration_of_even (hc : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
    Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, ∏ i ∈ s, (moebius (n + i + 1) : ℝ)) / (N : ℝ))
      atTop (𝓝 0)) : Concentration := by
  intro ε he he'
  let d := ε ^ 2 / 8
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d, hd, fun M => ?_⟩
  obtain ⟨L, hL⟩ := exists_nat_gt (3 / (ε * d))
  let H := max L M
  have hH : 3 / (ε * d) < (H : ℝ) :=
    hL.trans_le (by exact_mod_cast (le_max_left L M))
  have hcoef : 3 ≤ ε * Real.exp (d * H) := by
    calc
      3 ≤ ε * (d * H) := by
        rw [← mul_assoc, mul_comm]
        exact ((div_lt_iff₀ (mul_pos he hd)).mp hH).le
      _ ≤ ε * Real.exp (d * H) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (d * H)]) he.le
  refine ⟨H, le_max_right L M, fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
  · exact Eventually.of_forall fun N => by simp only [Finset.sum_const_zero]; positivity
  intro w hw
  let B (n : ℕ) :=
    (∏ i ∈ Finset.range H, (1 + ε / 2 * (moebius (n + 1 + i) : ℝ) * w i)) +
    (∏ i ∈ Finset.range H, (1 - ε / 2 * (moebius (n + 1 + i) : ℝ) * w i))
  have hlim : Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, B n) / (N : ℝ))
      atTop (𝓝 2) := by
    have hswap (n i : ℕ) : n + 1 + i = n + i + 1 := Nat.add_right_comm n 1 i
    simpa only [B, hswap] using
      even_product_mean (fun k => (moebius (k + 1) : ℝ)) hc H (ε / 2) w
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (2 : ℝ) < 3)),
    eventually_gt_atTop (0 : ℕ)] with N hBN hN
  have hsum : ∑ n ∈ Finset.range N, B n ≤ ε * Real.exp (d * H) * N := by
    have hpos : (0 : ℝ) < N := by exact_mod_cast hN
    exact ((div_lt_iff₀ hpos).mp hBN).le.trans (mul_le_mul_of_nonneg_right hcoef hpos.le)
  simp only [sub_zero]
  calc
    _ ≤ ∑ n ∈ Finset.range N, (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H) * B n :=
      Finset.sum_le_sum fun n _ => moebius_product_excess_bound H n w hw ε he he'
    _ = (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H) * ∑ n ∈ Finset.range N, B n :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (H : ℝ) * Real.exp (-(ε ^ 2 / 4) * H) * (ε * Real.exp (d * H) * N) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ε * N * H / Real.exp (d * H) := by
      have hx : Real.exp (-(ε ^ 2 / 4) * H) =
          (Real.exp (d * H) * Real.exp (d * H))⁻¹ := by
        rw [← Real.exp_add, ← Real.exp_neg]
        congr 1
        unfold d
        ring
      rw [hx]
      field_simp

theorem bounded_real (conc : Concentration)
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X) (hT : Continuous T)
    (ht : Dynamics.coverEntropy T Set.univ = 0) (g : X → ℝ) (hg : Continuous g)
    (hgb : ∀ y, |g y| ≤ 1) (x : X) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤
        (N : ℝ) / ((m : ℝ) + 1) := by
  have cover : OrbitCover := orbit_cover
  let ε : ℝ := 1 / (5 * ((m : ℝ) + 1))
  have he : 0 < ε := by unfold ε; positivity
  have he1 : ε ≤ 1 := by
    unfold ε
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨d, hd, lengths⟩ := conc ε he he1
  obtain ⟨M, hM⟩ := eventually_atTop.mp (cover X T hT ht g hg ε d he hd)
  obtain ⟨H, hH, b, _, hb, hw⟩ := lengths (max M 1)
  have hp : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  obtain ⟨C, hc, hnet⟩ := hM H (by omega)
  let a (n : ℕ) := (moebius (n+1) : ℝ) * g (T^[n+1] x)
  have ha (n : ℕ) : |a n| ≤ 1 := by
    unfold a
    rw [abs_mul]
    exact abs_product_le_one (by exact_mod_cast (abs_moebius_le_one (n := n+1)))
      (abs_nonneg _) (hgb _)
  let v (n : ℕ) := |∑ i ∈ Finset.range H, a (n+i)|
  let s (z : X) (n : ℕ) :=
    |∑ i ∈ Finset.range H, (moebius (n+1+i) : ℝ) * g (T^[i] z)|
  have hv (n : ℕ) : ∃ z ∈ C, v n ≤ s z n + ε * H := by
    obtain ⟨z, hz, hnear⟩ := hnet (T^[n+1] x)
    exact ⟨z, hz, block_approx T g x z n H ε hnear⟩
  have hs : ∀ᶠ N : ℕ in atTop, ∀ z ∈ C,
      ∑ n ∈ Finset.range N, max 0 (s z n - ε * H - b N n) ≤
        ε * N * H / Real.exp (d * H) := by
    apply (eventually_all_finset C).mpr
    exact fun z _ => hw (fun i => g (T^[i] z)) (fun i _ => hgb _)
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * (H : ℝ) / ε)
  apply eventually_atTop.mp
  filter_upwards [hb, hs, eventually_ge_atTop K] with N hbN hsN hKN
  have hcost : 2 * (H : ℝ) ≤ ε * N := by
    rw [mul_comm ε]
    exact (div_le_iff₀ he).mp (hK.trans (by exact_mod_cast hKN))
  have hsum := charge_cover C N H ε d he hc (b N) v s hbN hsN hv
  rw [sum_one_to_N]
  apply le_of_mul_le_mul_left _ hp
  calc
    _ ≤ (∑ n ∈ Finset.range N, v n) + 2 * (H : ℝ) * H := slide_bound a ha N H
    _ ≤ 4 * ε * N * H + ε * N * H :=
      add_le_add hsum (mul_le_mul_of_nonneg_right hcost hp.le)
    _ = _ := by
      unfold ε
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/488a1f5038b958de7e978b77c1df4cbd9fbff24b/proofs/wp-sarnak-conjecture.R1.H1.lean#L13-L94 (via LTS Wiki)
-- Credit: @58trgrgy2s-oss, Apache-2.0.
theorem real_to_complex
    (H : ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (g : X → ℝ), Continuous g → (∀ y : X, |g y| ≤ 1) → ∀ x : X,
          ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            |∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g (T^[n] x)| ≤ (N : ℝ) / ((m : ℝ) + 1))
    (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X) (hT : Continuous T)
    (hent : Dynamics.coverEntropy T Set.univ = 0)
    (f : X → ℂ) (hf : Continuous f) (x : X) :
    Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
        ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn isCompact_univ hf.continuousOn
  set K : ℝ := max B 0 + 1 with hK
  have hKpos : 0 < K := by positivity
  have hfK : ∀ y, ‖f y‖ ≤ K := fun y =>
    (hB y (Set.mem_univ y)).trans (by rw [hK]; linarith [le_max_left B 0])
  set g1 : X → ℝ := fun y => (f y).re / K with hg1
  set g2 : X → ℝ := fun y => (f y).im / K with hg2
  have hc1 : Continuous g1 := (Complex.continuous_re.comp hf).div_const K
  have hc2 : Continuous g2 := (Complex.continuous_im.comp hf).div_const K
  have hb1 : ∀ y, |g1 y| ≤ 1 := fun y => by
    rw [hg1, abs_div, abs_of_pos hKpos, div_le_one hKpos]
    exact (Complex.abs_re_le_norm _).trans (hfK y)
  have hb2 : ∀ y, |g2 y| ≤ 1 := fun y => by
    rw [hg2, abs_div, abs_of_pos hKpos, div_le_one hKpos]
    exact (Complex.abs_im_le_norm _).trans (hfK y)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m : ℕ := ⌈2 * K / ε⌉₊ with hm
  have hm' : 2 * K / ε ≤ m := Nat.le_ceil _
  have hm1 : 2 * K / ((m : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).1 hm'
    nlinarith
  obtain ⟨N1, hN1⟩ := H X T hT hent g1 hc1 hb1 x m
  obtain ⟨N2, hN2⟩ := H X T hT hent g2 hc2 hb2 x m
  refine ⟨max (max N1 N2) 1, fun N hN => ?_⟩
  have hN1' : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2' : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNpos : (0 : ℝ) < N := by
    have : 1 ≤ N := le_trans (le_max_right _ _) hN
    exact_mod_cast this
  -- the sum over range (N+1) equals the sum over Icc 1 N
  have hsub : ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x) =
      ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * f (T^[n] x) := by
    symm
    apply Finset.sum_subset
    · intro n hn
      simp only [Finset.mem_Icc] at hn
      simp only [Finset.mem_range]; omega
    · intro n hn hn'
      have : n = 0 := by
        simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hn hn'
        by_contra h0
        have := hn' (by omega)
        omega
      subst this
      simp
  set Ssum := ∑ n ∈ Finset.Icc 1 N, (moebius n : ℂ) * f (T^[n] x) with hS
  have hre : Ssum.re = K * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g1 (T^[n] x) := by
    rw [hS, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hg1]
    simp only [Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero]
    field_simp
  have him : Ssum.im = K * ∑ n ∈ Finset.Icc 1 N, (moebius n : ℝ) * g2 (T^[n] x) := by
    rw [hS, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [hg2]
    simp only [Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul, add_zero]
    field_simp
  have hnorm : ‖Ssum‖ ≤ 2 * K * (N / ((m : ℝ) + 1)) := by
    refine (Complex.norm_le_abs_re_add_abs_im Ssum).trans ?_
    rw [hre, him, abs_mul, abs_mul, abs_of_pos hKpos]
    have h1 := hN1 N hN1'
    have h2 := hN2 N hN2'
    nlinarith
  rw [dist_zero_right, hsub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc 1 / (N : ℝ) * ‖Ssum‖ ≤ 1 / (N : ℝ) * (2 * K * (N / ((m : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * K / ((m : ℝ) + 1) := by field_simp
    _ < ε := hm1

theorem sarnak_of_concentration (conc : Concentration) :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (f : X → ℂ), Continuous f → ∀ x : X,
          Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
              ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
            atTop (𝓝 0) := by
  intro X _ _ T hT ht f hf x
  exact real_to_complex (bounded_real conc) X T hT ht f hf x

theorem sarnak_of_overlap (hov : OverlapDecay) :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (f : X → ℂ), Continuous f → ∀ x : X,
          Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
              ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
            atTop (𝓝 0) := by
  intro X _ _ T hT ht f hf x
  exact sarnak_of_concentration (concentration_of_overlap hov) X T hT ht f hf x

theorem sarnak_of_even_correlations
    (hc : ∀ s : Finset ℕ, s.Nonempty → Even s.card →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ i ∈ s, (moebius (n + i + 1) : ℝ)) / (N : ℝ))
        atTop (𝓝 0)) :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
      Dynamics.coverEntropy T Set.univ = 0 →
        ∀ (f : X → ℂ), Continuous f → ∀ x : X,
          Tendsto (fun N : ℕ => (1 / (N : ℂ)) *
              ∑ n ∈ Finset.range (N + 1), (moebius n : ℂ) * f (T^[n] x))
            atTop (𝓝 0) := by
  intro X _ _ T hT ht f hf x
  exact sarnak_of_concentration (concentration_of_even hc) X T hT ht f hf x

end SarnakBlocks
