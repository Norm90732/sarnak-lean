module

public import Chowla.Levels.Scalar

/-! # Abstract harmonic tests for the finite walk

A test can be a complex-valued sequence. Only its real pairings and
squared-norm identity are needed. No Hilbert structure on the ambient
type of all functions is required. In particular the identities that
involve sums have hypotheses of admissibility (hence finite support in
the sequence application).
-/

@[expose] public section
noncomputable section

namespace Chowla.Levels

/-- The predicate test j r k A records support radius r and upper cost k
at level j. Level zero can ignore cost. The predicate itself places no
upper limit on the two budgets. Budget limits enter only the estimates. -/
structure System (T : Type*) where
  test : ℕ → ℝ → ℝ → T → Prop
  U : T → T
  size : T → ℝ
  cross : T → T → ℝ
  pair : ℕ → T → ℝ

namespace System

variable {T : Type*} (M : System T)

/-- The normalized real pairing, in the notation of §A.18. -/
def score (p : Params) (j : ℕ) (a : T) : ℝ := M.pair j a / p.D j

/-- A state after n moves. Store the score inequality after clearing the denominator. -/
structure State (p : Params) (n j : ℕ) (a : T) : Prop where
  level : j ≤ p.J
  legal : M.test j (p.radius n) (p.cost n) a
  unit : M.size a ≤ 1
  value : p.target n * p.D j ≤ M.pair j a

theorem State.score_ge {M : System T} {p : Params} {n j : ℕ} {a : T}
    (s : M.State p n j a) (h : Regular p) : p.target n ≤ M.score p j a :=
  (le_div_iff₀ (h.D_pos s.level)).2 s.value

variable [SMul ℝ T] [Sub T]

/-- Structural facts about admissible tests. The center of support and
block length are encoded in the level. The scalar in these rules is real. -/
structure Rules (ξ : ℝ) : Prop where
  nonneg (a : T) : 0 ≤ M.size a
  weaken {j : ℕ} {r r' k k' : ℝ} {a : T} :
    M.test j r k a → r ≤ r' → k ≤ k' → M.test j r' k' a
  scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.test j r (t * k) (t • a)
  sub {j : ℕ} {r k l : ℝ} {a b : T} :
    M.test j r k a → M.test j r l b → M.test j r (k + l) (a - b)
  size_scale {j : ℕ} {r k t : ℝ} {a : T} :
    M.test j r k a → 0 ≤ t → M.size (t • a) = t * M.size a
  size_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.size (a - t • b) ^ 2 =
      M.size a ^ 2 - 2 * t * M.cross a b + t ^ 2 * M.size b ^ 2
  pair_scale {j : ℕ} {r k : ℝ} {a : T} (t : ℝ) :
    M.test j r k a → M.pair j (t • a) = t * M.pair j a
  pair_sub {j : ℕ} {r r' k l : ℝ} {a b : T} (t : ℝ) :
    M.test j r k a → M.test j r' l b →
    M.pair j (a - t • b) = M.pair j a - t * M.pair j b
  lower {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.test j (r + ξ) (3 * k) (M.U a)
  recurrence {j : ℕ} {r k : ℝ} {a : T} :
    M.test (j + 1) r k a → M.pair (j + 1) a = M.pair j (M.U a)

/-- Local analytic inputs. The raising estimate is the one-sided form
of Lemma A.5. The terminal estimate uses only normalized tests at J.
The estimate at level zero has to hold for non-unit inputs too. -/
structure Inputs (p : Params) : Prop extends M.Rules p.ξ where
  raise {j : ℕ} {r k : ℝ} {a : T} :
    1 ≤ j → j < p.J → 1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test j r k a →
    ∃ c : T, M.test (j + 1) (r + 2 * p.ξ) (2 * k) c ∧
      RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))
  low {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test 0 r k a → M.pair 0 a ≤ 10 * M.size a
  terminal {r k : ℝ} {a : T} :
    1 ≤ r → r ≤ 3 → 1 ≤ k → k ≤ p.K → M.test p.J r k a → M.size a ≤ 1 →
    M.pair p.J a ≤ 10 * (p.q / 2) ^ p.J

namespace Inputs

variable {M : System T} {p : Params} (H : M.Inputs p)
include H

theorem contraction {j : ℕ} {r k : ℝ} {a c : T} (he : 0 ≤ p.ε)
    (ha : M.test j r k a) (hc : M.test (j+1) (r + 2*p.ξ) (2*k) c)
    (e : RaiseBound p.ε (M.size (M.U a)) (M.size c) (M.cross a (M.U c)) (M.size (M.U c))) :
    M.size (M.U a) ≤ M.size a + 2 * p.ε := by
  apply e.lowered_le (H.nonneg _) he
  have hs := sq_nonneg (M.size (a - (1:ℝ) • M.U c))
  rw [H.size_sub 1 ha (H.lower hc)] at hs
  simpa only [mul_one, one_pow, one_mul] using hs

/-- Iterating just the unnormalized lowering. The total budget and radius
are hypotheses so the estimate at the next lower level needs no slack. -/
theorem descent (h : Regular p) {j : ℕ} (hj : j < p.J) {r k : ℝ} {a : T}
    (hr : 1 ≤ r) (hr' : r + (j : ℝ) * p.ξ ≤ 3)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K) (ha : M.test j r k a) :
    M.pair j a ≤ 10 * (M.size a + (j : ℝ) * (2 * p.ε)) := by
  induction j generalizing r k a with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, add_zero, pow_zero, mul_one] at hr' hk' ⊢
    exact H.low hr hr' hk hk' ha
  | succ j ih =>
    have hξ := h.xi_nonneg
    have hr₃ : r ≤ 3 := by
      linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) * p.ξ by positivity]
    have hk₃ : k ≤ p.K :=
      (le_mul_of_one_le_right (by linarith : 0 ≤ k)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3))).trans hk'
    obtain ⟨c, hc, e⟩ := H.raise (Nat.succ_pos _) hj hr hr₃ hk hk₃ ha
    have hv := H.contraction h.eps_nonneg ha hc e
    have hrstep : r + p.ξ + (j : ℝ) * p.ξ ≤ 3 := by
      rw [Nat.cast_succ] at hr'
      linarith
    have hkstep : 3 * k * 3 ^ j ≤ p.K := by
      rw [pow_succ] at hk'
      linarith
    have hstep := ih (Nat.lt_of_succ_lt hj) (by linarith : 1 ≤ r + p.ξ)
      hrstep (by linarith : 1 ≤ 3 * k) hkstep (H.lower ha)
    rw [H.recurrence ha, Nat.cast_succ]
    linarith only [hv, hstep]

/-- The bound (E:all) over the whole interior, derived from the base. -/
theorem interior_bound (h : Regular p) {j : ℕ} {r k : ℝ} {a : T}
    (hj : j < p.J) (hr : 1 ≤ r) (hr' : r ≤ 5 / 2)
    (hk : 1 ≤ k) (hk' : k * 3 ^ j ≤ p.K)
    (ha : M.test j r k a) (hu : M.size a ≤ 1) : M.pair j a ≤ 20 := by
  have hj' : (j : ℝ) ≤ p.J := by exact_mod_cast hj.le
  have hr₃ : r + (j : ℝ) * p.ξ ≤ 3 := by
    linarith [h.descent_width, mul_le_mul_of_nonneg_right hj' h.xi_nonneg]
  have hd := H.descent h hj hr hr₃ hk hk' ha
  have he : 0 ≤ 2 * p.ε := by linarith [h.eps_nonneg]
  linarith only [hd, hu, h.eps_depth, mul_le_mul_of_nonneg_right hj' he]

/-- Endpoints cannot accommodate even the initial score. -/
theorem interior (h : Regular p) {n j : ℕ} {a : T} (hn : n ≤ p.N)
    (s : M.State p n j a) : 1 ≤ j ∧ j < p.J := by
  have hr := h.radius_ge n
  have hr' : p.radius n ≤ 3 := by linarith [h.radius_le hn]
  have hk := h.cost_ge n
  have hk' := h.cost_le hn
  constructor
  · by_contra! hj
    have : j = 0 := by omega
    subst j
    have hlo := H.low hr hr' hk hk' s.legal
    have hval := s.value
    rw [Params.D_zero, mul_one] at hval
    linarith [s.unit, h.target_ge n]
  · refine lt_of_le_of_ne s.level ?_
    intro heq
    subst j
    have hhi := H.terminal hr hr' hk hk' s.legal s.unit
    have hscale := h.D_lower (le_refl p.J)
    have hpos := h.D_pos (le_refl p.J)
    linarith only [hhi, s.value, hscale, hpos,
      mul_le_mul_of_nonneg_right (h.target_ge n) hpos.le]

end Inputs
end System
end Chowla.Levels

