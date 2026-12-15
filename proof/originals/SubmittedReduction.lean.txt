import OMAReductions.R_wp_sarnak_conjecture_R1_H2_R2

-- Reduction wp-sarnak-conjecture.R1.H2.R2.H2.R1 of step wp-sarnak-conjecture.R1.H2.R2.H2
-- Credit: @Norm90732

/-!
# Sliding blocks and a common exceptional set for Sarnak's conjecture

Following the block argument of Sarnak, as explained in Tao's 2012 post
The Chowla conjecture and the Sarnak conjecture, use orbit representatives
instead of rounding the observable. For a fixed length we need concentration
only eventually for each representative. A common exceptional set is affordable
even when its density has no exponential decay.
-/

namespace OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R1

open Filter Topology ArithmeticFunction

/-- At each positive tolerance and rate, sufficiently long orbit segments admit a
finite set of representative orbits whose cardinality grows below this rate. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : X → X), Continuous T →
    Dynamics.coverEntropy T Set.univ = 0 → ∀ (g : X → ℝ), Continuous g →
    ∀ ε d : ℝ, 0 < ε → 0 < d →
    ∀ᶠ H : ℕ in atTop, ∃ C : Finset X, (C.card : ℝ) ≤ Real.exp (d * H) ∧
      ∀ y : X, ∃ z ∈ C, ∀ i < H, |g (T^[i] y) - g (T^[i] z)| ≤ ε

/-- Weighted Möbius block concentration with a common error budget.
At arbitrarily large fixed lengths H we may discard, for example, εN bad starts
by setting b N n to H there. The budget must be chosen before the weights.
The eventual threshold for N may depend on the weights. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ d : ℝ, 0 < d ∧ ∀ M : ℕ, ∃ H : ℕ, M ≤ H ∧
    ∃ b : ℕ → ℕ → ℝ, (∀ N n, 0 ≤ b N n) ∧
      (∀ᶠ N : ℕ in atTop, ∑ n ∈ Finset.range N, b N n ≤ ε * N * H) ∧
      ∀ w : ℕ → ℝ, (∀ i < H, |w i| ≤ 1) → ∀ᶠ N : ℕ in atTop,
        (∑ n ∈ Finset.range N, max 0
          (|∑ i ∈ Finset.range H, (moebius (n + 1 + i) : ℝ) * w i| - ε * H - b N n))
          ≤ ε * N * H / Real.exp (d * H)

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
        have hm := OMA.R_wp_sarnak_conjecture_R1_H2_R2.abs_moebius_le_one (n + 1 + i)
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


/- A sufficient condition for H2. The two products cancel the odd subsets.
Each distinct shift occurs at most once. No assumption on mixed moments with
squared factors is needed. The even correlations remain a hypothesis. -/

open ArithmeticFunction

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
  apply Finset.prod_le_prod (fun i _ => (Real.exp_pos _).le)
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
    exact mul_le_one₀ (by exact_mod_cast (abs_moebius_le_one (n := n + 1 + i)))
      (abs_nonneg _) (hw i hi)
  simpa only [mul_assoc] using
    product_excess_bound H (fun i => (moebius (n + 1 + i) : ℝ) * w i) h ε he he'

open Filter Topology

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
      rw [if_pos rfl]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp [M, c, hN', one_add_one_eq_two]
    · rw [if_neg hs]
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
      atTop (𝓝 0)) : H2 := by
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

theorem main : H1 → H2 → OMA.R_wp_sarnak_conjecture_R1_H2_R2.H2 := by
  intro cover conc X _ _ T hT ht g hg hgb x _ m _
  let ε : ℝ := 1 / (15 * ((m : ℝ) + 1))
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
    exact mul_le_one₀ (OMA.R_wp_sarnak_conjecture_R1_H2_R2.abs_moebius_le_one _)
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

end OMA.R_wp_sarnak_conjecture_R1_H2_R2_H2_R1
