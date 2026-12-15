module

public import Chowla.Entropy.Sparse
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Paired incidences in disjoint prime slots

The doubling bound only uses nonnegativity and symmetry. Thus it also
applies to arbitrary nonnegative exclusion factors in the bins.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Entropy

section OneSlot

variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The extra mark from a second letter in the same bin, with exclusion
factors on all other letters. -/
def extraMark (K E : T → ℝ) (r : T) : ℝ :=
  ((Fintype.card T : ℝ) - 1)⁻¹ *
    ∑ s ∈ univ.erase r, K s * ∏ t ∈ (univ.erase r).erase s, E t

omit [DecidableEq T] in
private theorem coeff_nonneg (r : T) : 0 ≤ ((Fintype.card T : ℝ) - 1)⁻¹ := by
  have h : 1 ≤ Fintype.card T := Fintype.card_pos_iff.mpr ⟨r⟩
  exact inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast h))

theorem extraMark_nonneg {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 0 ≤ extraMark K E r :=
  mul_nonneg (coeff_nonneg r) <| sum_nonneg fun s _ =>
    mul_nonneg (hK s) (prod_nonneg fun t _ => hE t)

/-- Each term with ordered pair (r,s) also occurs with the two letters
reversed. This bounds one letter by half of the mass of the whole bin. -/
theorem two_mul_mark_le_sum {K E : T → ℝ} (hK : ∀ r, 0 ≤ K r) (hE : ∀ r, 0 ≤ E r)
    (r : T) : 2 * (K r * extraMark K E r) ≤ ∑ s, K s * extraMark K E s := by
  let p (x y : T) := K x * (((Fintype.card T : ℝ) - 1)⁻¹ *
    (K y * ∏ t ∈ (univ.erase x).erase y, E t))
  have hs (x : T) : K x * extraMark K E x = ∑ y ∈ univ.erase x, p x y := by
    simp only [extraMark, p, mul_sum]
  have hsym (x y : T) : p x y = p y x := by
    unfold p
    rw [Finset.erase_right_comm]
    ring
  have hn (x y : T) : 0 ≤ p x y :=
    mul_nonneg (hK x) (mul_nonneg (coeff_nonneg x) (mul_nonneg (hK y)
      (prod_nonneg fun t _ => hE t)))
  rw [← sum_erase_add _ (fun s => K s * extraMark K E s) (mem_univ r), two_mul]
  refine add_le_add_left ?_ _
  rw [hs]
  refine sum_le_sum fun s hsr => ?_
  rw [hsym, hs]
  exact single_le_sum (fun y _ => hn s y)
    (mem_erase.mpr ⟨Ne.symm (mem_erase.mp hsr).1, mem_univ _⟩)

end OneSlot

section ManySlots

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : ι → Type*} [∀ i, Fintype (R i)]

/-- Posterior bound for the actual product of a mark and its extra mark. -/
theorem paired_posterior [∀ i, DecidableEq (R i)] {K E : ∀ i, R i → ℝ}
    {w : (∀ i, R i) → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hK : ∀ i r, 0 ≤ K i r) (hE : ∀ i r, 0 ≤ E i r)
    (hw : ∀ d, w d = a * ∏ i, (K i (d i) * extraMark (K i) (E i) (d i)))
    (d : ∀ i, R i) : post w d ≤ ((2 : ℝ)^Fintype.card ι)⁻¹ :=
  post_le_of_doubled_slots w a (fun i r => K i r * extraMark (K i) (E i) r) ha
    (fun i r => mul_nonneg (hK i r) (extraMark_nonneg (hK i) (hE i) r))
    (fun i => two_mul_mark_le_sum (hK i) (hE i)) hw d

omit [DecidableEq ι] [∀ i, Fintype (R i)] in
/-- Distinct tuples drawn from disjoint prime slots supply the large
coprime factor needed in the row intersection estimate. -/
theorem prime_slot_separation {H : ℕ} (r : ∀ i, R i → ℕ)
    (hp : ∀ i t, (r i t).Prime) (hH : ∀ i t, H ≤ r i t)
    (hinj : ∀ i, Function.Injective (r i))
    (hsep : ∀ i j t u, r i t = r j u → i = j)
    (d e : ∀ i, R i) (hne : d ≠ e) :
    ∃ q, q ∣ (∏ i, r i (e i)) ∧ (∏ i, r i (d i)).Coprime q ∧ H ≤ q := by
  have hdiff : ∃ i, d i ≠ e i := by
    by_contra hn
    exact hne (funext fun i => by by_contra h; exact hn ⟨i,h⟩)
  obtain ⟨i, hi⟩ := hdiff
  refine ⟨r i (e i), dvd_prod_of_mem _ (mem_univ i), ?_, hH _ _⟩
  refine Nat.Coprime.prod_left fun j _ => (Nat.coprime_primes (hp j (d j)) (hp i (e i))).mpr ?_
  intro he
  have hij := hsep j i (d j) (e i) he
  subst j
  exact hi (hinj i he)

end ManySlots
end Chowla.Entropy
