module

public import Chowla.Entropy.Pinsker

/-! # Conditional expectation and entropy on a finite weighted space

The weights need not sum to one. Conditional means on a null fibre are zero.
Entropies use natural logarithms and are integrated against the original weights.
-/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy

variable {Ω R R' M : Type*} [Fintype Ω] [DecidableEq R] [DecidableEq R']
  [Fintype M] [DecidableEq M]

/-- The fibre of an observation through a given point. -/
def fiber (G : Ω → R) (x : Ω) : Finset Ω := univ.filter (fun i => G i = G x)

/-- Mass of the fibre through a point. -/
def mass (p : Ω → ℝ) (G : Ω → R) (x : Ω) : ℝ := ∑ i ∈ fiber G x, p i

/-- Mean given an observation, with default value zero. -/
def cond (p : Ω → ℝ) (G : Ω → R) (a : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ i ∈ fiber G x, p i * a i) / mass p G x

/-- Conditional probability of a single letter. -/
def prob (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) (x : Ω) (m : M) : ℝ :=
  cond p G (fun i => if A i = m then 1 else 0) x

/-- Conditional Shannon entropy in nats, multiplied by the total mass. -/
def ent (p : Ω → ℝ) (G : Ω → R) (A : Ω → M) : ℝ :=
  ∑ i, p i * (-Real.log (prob p G A i (A i)))

variable {p a z : Ω → ℝ} {G : Ω → R} {G' : Ω → R'} {A : Ω → M} {x y : Ω}

@[simp]
lemma mem_fiber : x ∈ fiber G y ↔ G x = G y := by simp [fiber]

lemma mass_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) : 0 ≤ mass p G x :=
  sum_nonneg fun i _ => hp i

lemma mass_pos (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) : 0 < mass p G x :=
  sum_pos' (fun i _ => hp i) ⟨x, by simp, hx⟩

lemma mass_eq_of_eq (h : G x = G y) : mass p G x = mass p G y := by
  simp [mass, fiber, h]

lemma cond_eq_of_eq (h : G x = G y) : cond p G a x = cond p G a y := by
  simp [cond, mass, fiber, h]

omit [Fintype M] in
lemma prob_eq_of_eq (h : G x = G y) : prob p G A x = prob p G A y := by
  funext m
  exact cond_eq_of_eq h

lemma cond_abs_le_one (hp : ∀ i, 0 ≤ p i) (ha : ∀ i, |a i| ≤ 1) (x : Ω) :
    |cond p G a x| ≤ 1 := by
  unfold cond
  rw [abs_div, abs_of_nonneg (mass_nonneg hp x)]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hp i)]
  exact mul_le_of_le_one_right (hp i) (ha i)

/-- Conditional expectation preserves pairings with functions of the observation. -/
lemma sum_mul_cond (hp : ∀ i, 0 ≤ p i) (hz : ∀ i j, G i = G j → z i = z j) :
    (∑ i, p i * a i * z i) = ∑ i, p i * cond p G a i * z i := by
  classical
  calc
    _ = ∑ i, ∑ j ∈ fiber G i, p j * (p i * a i * z i / mass p G i) := by
      apply sum_congr rfl
      intro i _
      rw [← sum_mul, ← show mass p G i = ∑ j ∈ fiber G i, p j from rfl]
      rcases (hp i).eq_or_lt with hi | hi
      · simp [← hi]
      exact (mul_div_cancel₀ _ (mass_pos (G := G) hp hi).ne').symm
    _ = ∑ j, ∑ i ∈ fiber G j, p j * (p i * a i * z j / mass p G j) := by
      simp only [fiber, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      by_cases h : G i = G j
      · simp [h, hz i j h, mass_eq_of_eq (p := p) h]
      · simp [h, Ne.symm h]
    _ = _ := by
      apply sum_congr rfl
      intro j _
      simp only [cond, ← mul_sum, div_eq_mul_inv, ← sum_mul]
      ring

omit [Fintype M] in
lemma prob_nonneg (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    0 ≤ prob p G A x m := by
  apply div_nonneg _ (mass_nonneg hp x)
  exact sum_nonneg fun i _ => mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

omit [Fintype M] in
lemma prob_le_one (hp : ∀ i, 0 ≤ p i) (x : Ω) (m : M) :
    prob p G A x m ≤ 1 := by
  refine (le_abs_self _).trans (cond_abs_le_one hp ?_ x)
  intro i
  split <;> norm_num

/-- Expectation of a function of a letter under its conditional distribution. -/
lemma cond_comp_eq_sum_prob (f : M → ℝ) (x : Ω) :
    cond p G (f ∘ A) x = ∑ m, prob p G A x m * f m := by
  simp only [prob, cond, div_eq_mul_inv, sum_mul]
  rw [sum_comm (s := (univ : Finset M))]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_ite, ite_mul]
  ring

lemma sum_prob_eq_one (hp : ∀ i, 0 ≤ p i) (hx : 0 < p x) :
    ∑ m, prob p G A x m = 1 := by
  have h := cond_comp_eq_sum_prob (G := G) (p := p) (A := A) (fun _ => 1) x
  simp only [cond, Function.comp_apply, mul_one] at h
  rw [← h]
  exact div_self (mass_pos (G := G) hp hx).ne'

omit [Fintype M] in
lemma prob_pos_of_refines (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hx : 0 < p x)
    (m : M) (hm : 0 < prob p G' A x m) : 0 < prob p G A x m := by
  unfold prob cond at *
  rw [lt_div_iff₀ (mass_pos hp hx), zero_mul] at hm
  refine div_pos (lt_of_lt_of_le hm ?_) (mass_pos hp hx)
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro i hi
    exact mem_fiber.mpr (href i x (mem_fiber.mp hi))
  · intro i _ _
    exact mul_nonneg (hp i) (by by_cases h : A i = m <;> simp [h])

/-- The rule of total expectation for a function of the letter and the label. -/
lemma sum_mul_prob {F : Ω → M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hF : ∀ i j, G i = G j → F i = F j) :
    (∑ i, p i * F i (A i)) = ∑ i, p i * ∑ m, prob p G A i m * F i m := by
  calc
    _ = ∑ i, ∑ m, p i * (if A i = m then 1 else 0) * F i m := by
      refine sum_congr rfl fun i _ => ?_
      simp [mul_ite, ite_mul]
    _ = ∑ i, ∑ m, p i * prob p G A i m * F i m := by
      rw [sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      exact sum_mul_cond hp (z := fun i => F i m) (fun i j h => congrFun (hF i j h) m)
    _ = _ := by simp only [mul_sum, mul_assoc]

omit [Fintype M] in
lemma ent_nonneg (hp : ∀ i, 0 ≤ p i) : 0 ≤ ent p G A := by
  refine sum_nonneg fun i _ => mul_nonneg (hp i) (neg_nonneg.mpr ?_)
  exact Real.log_nonpos (prob_nonneg hp _ _) (prob_le_one hp _ _)

lemma ent_eq_sum_prob (hp : ∀ i, 0 ≤ p i) :
    ent p G A = ∑ i, p i * ∑ m, prob p G A i m * (-Real.log (prob p G A i m)) := by
  apply sum_mul_prob (F := fun i m => -Real.log (prob p G A i m)) hp
  intro i j h
  rw [prob_eq_of_eq (p := p) (A := A) h]

lemma ent_le_card (hp : ∀ i, 0 ≤ p i) :
    ent p G A ≤ (∑ i, p i) * Real.log (Fintype.card M) := by
  rw [ent_eq_sum_prob hp, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  refine mul_le_mul_of_nonneg_left ?_ hi.le
  have hc : 0 < (Fintype.card M : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨A i⟩
  have h1 : (∑ _ : M, (Fintype.card M : ℝ)⁻¹) = 1 := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h2 := sum_prob_eq_one (G := G) (A := A) hp hi
  have h := kl_nonneg (prob_nonneg hp i) (fun _ : M => (inv_pos.mpr hc).le)
    h2 h1 (fun _ _ => inv_pos.mpr hc)
  simp only [kl, Real.log_inv, mul_sub, sum_sub_distrib, ← sum_mul, h2, one_mul] at h
  simp only [mul_neg, sum_neg_distrib]
  linarith

/-- The loss of conditional entropy under a refinement is the integrated
relative entropy of the refined law against the former law. -/
lemma ent_sub_eq_sum_kl (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) :
    ent p G A - ent p G' A = ∑ i, p i * kl (prob p G' A i) (prob p G A i) := by
  let F := fun i m => Real.log (prob p G' A i m) - Real.log (prob p G A i m)
  have hF : ∀ i j, G' i = G' j → F i = F j := by
    intro i j h
    unfold F
    rw [prob_eq_of_eq (p := p) (A := A) h,
      prob_eq_of_eq (p := p) (A := A) (href i j h)]
  refine Eq.trans ?_ (sum_mul_prob (A := A) hp hF)
  unfold ent
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma ent_le_of_refines (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) : ent p G' A ≤ ent p G A := by
  rw [← sub_nonneg, ent_sub_eq_sum_kl hp href]
  refine sum_nonneg fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  exact mul_nonneg hi.le (kl_nonneg (prob_nonneg hp i) (prob_nonneg hp i)
    (sum_prob_eq_one hp hi) (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi))

/-- Conditional Pinsker bound for a bounded function of a finite message.
The partition may be refined by arbitrary additional information. -/
lemma cond_sq_le_ent_sub {f : M → ℝ} (hp : ∀ i, 0 ≤ p i)
    (href : ∀ i j, G' i = G' j → G i = G j) (hf : ∀ m, |f m| ≤ 1) :
    (∑ i, p i * (cond p G' (f ∘ A) i - cond p G (f ∘ A) i)^2) ≤
      2 * (ent p G A - ent p G' A) := by
  rw [ent_sub_eq_sum_kl hp href, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rw [mul_left_comm 2, cond_comp_eq_sum_prob, cond_comp_eq_sum_prob]
  exact mul_le_mul_of_nonneg_left
    (pinsker_test (prob_nonneg hp i) (prob_nonneg hp i) (sum_prob_eq_one hp hi)
      (sum_prob_eq_one hp hi) (prob_pos_of_refines hp href hi) hf) hi.le

end Chowla.Entropy
