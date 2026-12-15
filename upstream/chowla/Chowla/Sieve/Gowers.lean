module

public import Chowla.Sieve.Cubes
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Gowers bounds for the centered sieve on an interval -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

/-- Inclusion-exclusion on the set of tested forms. -/
theorem centered_moment {ι Ω : Type*} [DecidableEq ι] [Fintype Ω]
    (U : Finset ι) (hu : U.Nonempty) (w : Ω → ℝ) (f : Ω → ι → ℝ)
    {ε : ℝ} (h : ∀ S ⊆ U, |(𝔼 x, w x * ∏ i ∈ S, f x i) - 𝔼 x, w x| ≤ ε) :
    |𝔼 x, w x * ∏ i ∈ U, (f x i - 1)| ≤ (2 : ℝ)^U.card * ε := by
  have hz : (∑ T ∈ U.powerset, (-1 : ℝ)^T.card) = 0 := by
    have he := congrArg (fun z : ℤ => (z : ℝ))
      (sum_powerset_neg_one_pow_card_of_nonempty hu)
    push_cast at he
    exact he
  have he (x : Ω) :
      w x * ∏ i ∈ U, (f x i - 1) =
      ∑ T ∈ U.powerset, (-1 : ℝ)^T.card * (w x * ∏ i ∈ U \ T, f x i - w x) := by
    rw [prod_sub (f x) (fun _ => 1) U]
    simp only [prod_const_one, mul_one, mul_sub, sum_sub_distrib]
    rw [← sum_mul, hz, zero_mul, sub_zero, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp only [he]
  rw [expect_sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _T ∈ U.powerset, ε := by
      refine sum_le_sum fun T _ => ?_
      rw [← mul_expect, expect_sub_distrib, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      exact h _ sdiff_subset
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powerset]; push_cast; rfl

variable {κ J : Type*} [Fintype J]

/-- The discrepancy is supported on the half-open interval in canonical
representatives. No comparison between its endpoints and N is required. -/
def centered (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) {N : ℕ} (z : ZMod N) : ℂ :=
  if z.val ∈ Ico lo hi then ((majorant q B r z.val - 1 : ℝ) : ℂ) else 0

private lemma conjugation_real (j : ℕ) (a : ℝ) :
    conjugationPower j (a : ℂ) = (a : ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower, ih]

variable {N s : ℕ}

lemma centered_product (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (x : Cube N s) :
    mixedCubeProduct (fun _ : Vertex s => centered q B r lo hi) x.1 x.2 =
      ((window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) : ℝ) : ℂ) := by
  unfold mixedCubeProduct window
  split
  next h =>
    rw [one_mul, Complex.ofReal_prod]
    refine prod_congr rfl fun ω hω => ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_left (h ω hω), conjugation_real]
  next h =>
    rw [zero_mul, Complex.ofReal_zero]
    push Not at h
    obtain ⟨ω, hω, hn⟩ := h
    refine prod_eq_zero hω ?_
    change conjugationPower _ (centered q B r lo hi (vertex N ω x)) = _
    rw [centered, ite_eq_right hn, map_zero]

variable [NeZero N]

lemma centered_gowersMoment (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (lo hi : ℕ) (s N : ℕ) [NeZero N] :
    (gowersMoment s (centered q B r lo hi (N := N))).re =
      𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω, (majorant q B r (vertex N ω x).val - 1) := by
  let f (x : Cube N s) := mixedCubeProduct
    (fun _ : Vertex s => centered q B r lo hi) x.1 x.2
  have he : gowersMoment s (centered q B r lo hi (N := N)) = 𝔼 x, f x := by
    rw [← mixedGowersMoment_const, mixedGowersMoment_eq_expect_cube]
    symm
    simpa using (Finset.expect_product' (univ : Finset (Fin s → ZMod N))
      (univ : Finset (ZMod N)) (fun h z => f (h,z)))
  rw [he, expect_re]
  exact expect_congr rfl fun x _ => by rw [show f x = _ from centered_product q B r lo hi x,
    Complex.ofReal_re]

variable [Fintype κ] {q : κ → ℕ}

/-- The only analytic parameter is an explicit upper bound for the
mixed-moment errors at the finitely many sizes t ≤ 2^s. -/
theorem gowers_bound (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (lo hi : ℕ) (hs : 0 < s)
    {ε : ℝ} (he : ∀ t ≤ 2^s, cubeError q B r N s t ≤ ε) :
    gowersNorm s (centered q B r lo hi (N := N)) ^ (2^s) ≤ (2 : ℝ)^(2^s : ℕ) * ε := by
  cases s with
  | zero => omega
  | succ s =>
    rw [gowersNorm_pow, centered_gowersMoment]
    have hcV : (univ : Finset (Vertex (s+1))).card = 2^(s+1) := by
      simp [Vertex]
    refine (le_abs_self _).trans ?_
    conv_rhs => rw [← hcV]
    refine centered_moment univ univ_nonempty _
      (fun (x : Cube N (s+1)) ω => majorant q B r (vertex N ω x).val) ?_
    intro S hS
    exact (cube_mixed (N := N) hq hc B r hdis S lo hi).trans
      (he S.card ((card_le_card hS).trans hcV.le))

end Chowla.Sieve
