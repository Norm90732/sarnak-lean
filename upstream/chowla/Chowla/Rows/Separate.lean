module

public import Chowla.Rows.Moment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Separating public row data from auxiliary flags -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar
open scoped BigOperators
namespace Chowla.Rows

/-- The old weight may have arbitrary dependence within its residue modulus. -/
structure Geometry (M N H e m : ℕ) [NeZero M] (W : ℕ → ℝ) (B : ℝ) : Prop where
  positive : 0 < N
  divisor : 0 < e
  length : 0 < H
  short : N ≤ e*H
  long : e*H ≤ 3*N
  base : m ∣ M
  step : e ∣ M
  coprime : e.Coprime m
  depends : Depends m W
  nonneg : ∀ x, 0 ≤ W x
  bound : ∀ x, W x ≤ B
  average : Haar.mean M W ≤ 1

/-- The auxiliary measure need only involve primes strictly above H and at least 8. -/
structure Auxiliary (M H e m : ℕ) [NeZero M] (Z : ℕ → ℝ) (R δ : ℝ) : Prop
    extends Marginal M Z R δ where
  support : ∃ S : Finset ℕ, Flags S Z ∧
    (∀ p ∈ S, p.Prime) ∧ (∀ p ∈ S, H < p) ∧ (∀ p ∈ S, 8 ≤ p) ∧
    (∀ p ∈ S, e.Coprime p) ∧ (∀ p ∈ S, m.Coprime p) ∧ (∀ p ∈ S, p ∣ M)

variable {M N H e m : ℕ} [NeZero M] {W Z : ℕ → ℝ} {B R δ D t : ℝ}

omit [NeZero M] in
theorem modulus_dvd {S : Finset ℕ} (hp : ∀ p ∈ S, p.Prime)
    (hd : ∀ p ∈ S, p ∣ M) : Erase.modulus S ∣ M := by
  unfold Erase.modulus
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [prod_insert hps]
    have hc : p.Coprime (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes (hp p (mem_insert_self _ _)) (hp q (mem_insert_of_mem hq))).mpr
        (by rintro rfl; contradiction)
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih (fun _ h => hp _ (mem_insert_of_mem h)) (fun _ h => hd _ (mem_insert_of_mem h)))

theorem Auxiliary.depends (hz : Auxiliary M H e m Z R δ) : Depends M Z := by
  obtain ⟨_, hf, _, _, _, _, _, hd⟩ := hz.support
  exact hf.depends hd

theorem Geometry.period (g : Geometry M N H e m W B) : e*m ∣ M :=
  g.coprime.mul_dvd_of_dvd_of_dvd g.step g.base

theorem Geometry.marked (g : Geometry M N H e m W B) :
    Depends (e*m) (fun n => Erase.mark e n * W n) :=
  ((Depends.mark e).of_dvd (dvd_mul_right _ _)).mul (g.depends.of_dvd (dvd_mul_left _ _))

theorem Geometry.mass (g : Geometry M N H e m W B) :
    Haar.mean M (fun n => Erase.mark e n * W n) ≤ 1 := by
  rw [mean_mul M g.step g.base g.coprime (Depends.mark e) g.depends, mean_mark M g.step, one_mul]
  exact g.average

theorem Geometry.tail (g : Geometry M N H e m W B) (hz : Auxiliary M H e m Z R δ)
    (hr : Rate B R δ D t) :
    Haar.mean M (fun n => Erase.mark e n * W n * (Z n - clip D Z n)) ≤ δ := by
  obtain ⟨S, hf, hp, _, _, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  have hh : Depends (Erase.modulus S) (fun n => Z n - clip D Z n) :=
    hf.modulus.map (fun z => z - min z D)
  rw [mean_mul M g.period (modulus_dvd hp hd) hc g.marked hh]
  have hr' := hz.toMarginal.clip_tail hr
  exact (mul_le_mul g.mass hr' (mean_nonneg M (fun _ => sub_nonneg.mpr (min_le_left _ _)))
    zero_le_one).trans_eq (one_mul δ)

private theorem active_sum (L : ℕ) (hL : 0 < L) (F : ℕ → ℕ → ℝ)
    (hx : ∀ z, Depends L (fun x => F x z)) (n : ℕ) :
    F n n = ∑ c ∈ range L, (if n % L = c then 1 else 0) * F c n := by
  rw [sum_eq_single_of_mem (n%L) (mem_range.mpr (Nat.mod_lt _ hL))]
  · simp only [ite_true, one_mul]
    exact hx n _ _ (by simp [Nat.ModEq])
  intro c _ hc
  simp [Ne.symm hc]

/-- Complete-residue conditioning. -/
theorem separate_mean {L Q : ℕ} (hL : L ∣ M) (hQ : Q ∣ M) (hc : L.Coprime Q)
    (F : ℕ → ℕ → ℝ) (hx : ∀ z, Depends L (fun x => F x z))
    (hz : ∀ x, Depends Q (F x)) {C : ℝ} (h : ∀ x, Haar.mean M (F x) ≤ C) :
    Haar.mean M (fun n => F n n) ≤ C := by
  have hl := Nat.pos_of_dvd_of_pos hL (NeZero.pos _)
  let I (c n : ℕ) := if n%L = c then (1:ℝ) else 0
  have hi (c) : Depends L (I c) := by
    intro x y he
    simp only [I, show x%L = y%L from he]
  have hsum (n) : ∑ c ∈ range L, I c n = 1 := by
    simp [I, Nat.mod_lt n hl]
  have hs : ∑ c ∈ range L, Haar.mean M (I c) = 1 := by
    rw [← mean_sum M _ I]
    simp only [hsum, mean_const]
  let G (c n : ℕ) := I c n * F c n
  have he (n) : F n n = ∑ c ∈ range L, G c n := active_sum L hl F hx n
  simp only [he]
  rw [mean_sum M _ G]
  calc
    _ = ∑ c ∈ range L, Haar.mean M (I c) * Haar.mean M (F c) :=
      sum_congr rfl fun c _ => mean_mul M hL hQ hc (hi c) (hz c)
    _ ≤ ∑ c ∈ range L, Haar.mean M (I c) * C := by
      refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (mean_nonneg M ?_)
      intro n; unfold I; split <;> simp
    _ = _ := by rw [← sum_mul, hs, one_mul]

/-- Sum of the compensated payoffs on the actual hits. -/
def score (e : ℕ) (W Z : ℕ → ℝ) (δ D t : ℝ) (f : Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ sites N e n, payoff δ t (W (n+i.val)) (f i) (clip D Z (n+i.val))

theorem Geometry.score_period (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (D t : ℝ) (f : Fin N → ℝ) :
    Depends M (score e W Z δ D t f) := by
  intro x y h
  unfold score
  refine sum_congr (sites_congr (h.of_dvd g.step)) fun i _ => ?_
  unfold clip
  rw [g.depends _ _ ((h.of_dvd g.base).add_right i.val), hz.depends _ _ (h.add_right i.val)]

theorem Geometry.score_moment (g : Geometry M N H e m W B)
    (hz : Auxiliary M H e m Z R δ) (hr : Rate B R δ D t)
    (f : Fin N → ℝ) (hf : ∀ i, |f i| ≤ 4) :
    Haar.mean M (fun n => exp (score e W Z δ D t f n)) ≤ exp 18 := by
  obtain ⟨S, hflags, hp, hH, h8, he, hm, hd⟩ := hz.support
  have hc : (e*m).Coprime (Erase.modulus S) := Nat.Coprime.prod_right fun p h =>
    (he p h).mul_left (hm p h)
  let G (x) (i : Fin N) (z) := exp (payoff δ t (W (x+i.val)) (f i) (clip D Z z))
  have hg (x i) : Flags S (G x i) :=
    hflags.map (fun z => exp (payoff δ t (W (x+i.val)) (f i) (min z D)))
  let F (x z : ℕ) := ∏ i ∈ sites N e x, G x i (z+i.val)
  have hf' (n) : exp (score e W Z δ D t f n) = F n n := by unfold score F G; rw [exp_sum]
  simp only [hf']
  apply separate_mean g.period (modulus_dvd hp hd) hc F
  · intro z x y h
    unfold F
    refine prod_congr (sites_congr (h.of_dvd (dvd_mul_right e m))) fun i _ => ?_
    unfold G
    rw [g.depends _ _ ((h.of_dvd (dvd_mul_left m e)).add_right i.val)]
  · exact fun x a b h => prod_congr rfl fun i _ =>
      (hg x i).modulus _ _ (h.add_right i.val)
  intro x
  have hprod := product_moment M (sites N e x) Fin.val S hp h8 hd
    (fun p h => distinct_sites g.short (hH p h).le (he p h) x) (G x)
    (fun i _ => hg x i) (fun i _ =>
      hz.toMarginal.exp_bounds hr (g.nonneg _) (g.bound _) (hf i))
  refine hprod.trans ?_
  have hcost := exp_le_exp.mpr (cost_sites g.length g.divisor g.short hH x)
  have hle : (∏ i ∈ sites N e x, Haar.mean M (G x i)) ≤ 1 :=
    prod_le_one₀ (fun i _ => mean_nonneg M fun _ => (exp_pos _).le)
      (fun i _ => hz.toMarginal.exp_mean hr (g.nonneg _) (g.bound _) (hf i))
  exact (mul_le_of_le_one_right (exp_pos _).le hle).trans hcost

end Chowla.Rows
