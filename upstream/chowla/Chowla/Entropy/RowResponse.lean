module

public import Chowla.Entropy.RowGeometry
public import Chowla.Entropy.RowEnergy

/-! # Prime-row responses and conditional words -/

@[expose] public section
noncomputable section
open Finset

namespace Chowla.Entropy.Row

section Response

variable {M M' : Type*} {N q r : ℕ} {K T : ℝ}
  {b : M → Fin q} {a : M → ℕ → ℂ} {b' : M' → Fin r} {a' : M' → ℕ → ℂ}

/-- Row contribution, including the divisibility multiplier. -/
def response (b : M → Fin q) (a : M → ℕ → ℂ) (y : M) (x : Fin N) : ℂ :=
  (spike (b y) x : ℂ) * a y (x.val / q)

lemma norm_response_le (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) (x : Fin N) :
    ‖response b a y x‖ ≤ spike (b y) x * K := by
  rw [response, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (spike_nonneg ..)]
  exact mul_le_mul_of_nonneg_left (ha _ _) (spike_nonneg ..)

lemma response_test_le (hN : 0 < N) (hq : q ≤ 2 * N) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (ha : ∀ y k, ‖a y k‖ ≤ K) (y : M) {Z : Fin N → ℂ} (hZ : ∀ x, ‖Z x‖ ≤ T) :
    ‖pair (response b a y) Z‖ ≤ 3 * (K * T) := by
  refine (norm_pair_le _ _).trans ?_
  refine le_trans (b := avg (uniformLaw _) (fun x : Fin N => spike (b y) x * (K * T))) ?_ ?_
  · refine avg_mono uniformLaw_nonneg fun x => ?_
    rw [← mul_assoc]
    exact mul_le_mul (norm_response_le ha y x) (hZ x) (norm_nonneg _)
      (mul_nonneg (spike_nonneg ..) hK)
  · rw [avg_mul]
    exact mul_le_mul_of_nonneg_right (spike_mean_le hN hq _) (mul_nonneg hK hT)

lemma response_pair_le (ha : ∀ y k, ‖a y k‖ ≤ K) (ha' : ∀ y k, ‖a' y k‖ ≤ K)
    (y : M) (z : M') :
    ‖pair (N := N) (response b a y) (response b' a' z)‖ ≤ K ^ 2 * overlap N (b y) (b' z) := by
  refine (norm_pair_le _ _).trans ?_
  rw [overlap, ← mul_avg]
  refine avg_mono uniformLaw_nonneg fun x => ?_
  have h := norm_response_le (b := b) ha y x
  refine (mul_le_mul h (norm_response_le (b := b') ha' z x)
    (norm_nonneg _) ((norm_nonneg _).trans h)).trans_eq ?_
  ring

end Response

section Kernel

variable {M : Type*} [Fintype M] [DecidableEq M]
  {N q : ℕ} {K : ℝ} {u : M → ℝ} {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}

lemma aux_spike (hq : 0 < q) (hd : ∀ t, b (d t) = t) (u : M → ℝ) (x : Fin N) :
    avg (replaceLaw u b d (uniformLaw _)) (fun y => spike (b y) x) = 1 := by
  rw [avg_replaceLaw hd _ _ (fun t => spike t x)]
  exact uniform_spike hq x

lemma aux_response_le (hq : 0 < q) (hd : ∀ t, b (d t) = t)
    (hu : ∀ y, 0 ≤ u y) (ha : ∀ y k, ‖a y k‖ ≤ K) (x : Fin N) :
    ‖cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x)‖ ≤ K := by
  have h := replaceLaw_nonneg (b := b) (d := d) hu uniformLaw_nonneg
  refine ((norm_cav_le_avg h _).trans (avg_mono h (fun y => norm_response_le ha y x))).trans_eq ?_
  rw [avg_mul, aux_spike hq hd, one_mul]

/-- Conditional mean on the requested residue, with the zero word on a
null residue. Here `u` is the conditional distribution of the message. -/
lemma aux_response_eq (hq : 0 < q) (u : M → ℝ)
    (ha₀ : ∀ t k, a (d t) k = 0) (x : Fin N) :
    cav (replaceLaw u b d (uniformLaw _)) (fun y => response b a y x) =
      cav u (fun y => if (b y).val = x.val % q then a y (x.val / q) else 0) /
        (atom u b ⟨x.val % q, Nat.mod_lt _ hq⟩ : ℂ) := by
  let t : Fin q := ⟨x.val % q, Nat.mod_lt _ hq⟩
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  change _ = _ / (atom u b t : ℂ)
  rw [div_eq_mul_inv, ← cav_mul]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : (b y).val = x.val % q
  · have ht : b y = t := Fin.ext hy
    dsimp only
    rw [response, spike, ite_eq_left hy.symm, ite_eq_left hy]
    unfold replaceLaw fiberDensity
    rw [ht]
    by_cases hm : atom u b t = 0
    · by_cases hy' : y = d t
      · simp [hm, hy', ha₀]
      simp [hm, hy']
    rw [ite_eq_right hm, uniformLaw, Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_inv]
    have hq'' : ((q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq'
    field_simp
  · simp [response, spike, hy, Ne.symm hy]

end Kernel

section Conditional

variable {Ω R M : Type*} [Fintype Ω] [DecidableEq R] {N q : ℕ}

/-- Weights for the fibre of the common label intersected with a residue event. -/
def conditionalWeights (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (x : Ω) (n : Fin N) (y : Ω) :
    ℝ := if G y = G x ∧ (b y).val = n.val % q then p y else 0

/-- Conditional word on the requested residue. Division by zero gives zero. -/
def conditionalWord (p : Ω → ℝ) (G : Ω → R) (b : Ω → Fin q) (a : Ω → ℕ → ℂ)
    (x : Ω) (n : Fin N) : ℂ :=
  cav (conditionalWeights p G b x n) (fun y => a y (n.val / q)) /
    ((∑ y, conditionalWeights p G b x n y : ℝ) : ℂ)

variable [Fintype M] [DecidableEq M]

lemma cav_prob_eq_div (p : Ω → ℝ) (G : Ω → R) (Y : Ω → M) (x : Ω) (f : M → ℂ) :
    cav (prob p G Y x) f =
      cav (fun y => if G y = G x then p y else 0) (fun y => f (Y y)) / (mass p G x : ℂ) := by
  simp only [cav, prob, cond, fiber, sum_filter, div_eq_mul_inv, Complex.ofReal_mul,
    Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : G y = G x
  · simp [hy, mul_ite, apply_ite Complex.ofReal, ite_mul]
    ring
  simp [hy]

/-- The computed conditional row is the auxiliary mean on every fibre,
including null fibres and null residue events. -/
lemma aux_response_conditional {p : Ω → ℝ} (hp : ∀ x, 0 ≤ p x)
    (G : Ω → R) (Y : Ω → M) {b : M → Fin q} {d : Fin q → M} {a : M → ℕ → ℂ}
    (hq : 0 < q) (ha₀ : ∀ t k, a (d t) k = 0) (x : Ω) (n : Fin N) :
    cav (replaceLaw (prob p G Y x) b d (uniformLaw _)) (fun y => response b a y n) =
      conditionalWord p G (b ∘ Y) (a ∘ Y) x n := by
  let w := conditionalWeights p G (b ∘ Y) x n
  let t : Fin q := ⟨n.val % q, Nat.mod_lt _ hq⟩
  have hden : prob p G (b ∘ Y) x t = (∑ y, w y) / mass p G x := by
    unfold prob cond
    congr 1
    rw [fiber, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> simp [hy, w, conditionalWeights, Fin.ext_iff, t]
  have hnum : cav (fun y => if G y = G x then p y else 0)
      (fun y => if (b (Y y)).val = n.val % q then a (Y y) (n.val / q) else 0) =
      cav w (fun y => a (Y y) (n.val / q)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
      simp [hy, ht, w, conditionalWeights]
  rw [aux_response_eq hq _ ha₀, atom_prob, hden, cav_prob_eq_div, hnum, Complex.ofReal_div]
  rcases (mass_nonneg (G := G) hp x).eq_or_lt with hx | hx
  · have hw : ∑ y, w y = 0 := by
      refine le_antisymm (le_trans ?_ hx.ge) (sum_nonneg fun y _ => ite_nonneg (hp y) le_rfl)
      rw [mass, fiber, sum_filter]
      refine sum_le_sum fun y _ => ?_
      by_cases hy : G y = G x <;> by_cases ht : (b (Y y)).val = n.val % q <;>
        simp [w, conditionalWeights, hy, ht, hp y]
    change _ = cav w (fun y => a (Y y) (n.val / q)) / ((∑ y, w y : ℝ) : ℂ)
    simp [hw]
  rw [div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rfl

end Conditional
end Chowla.Entropy.Row

