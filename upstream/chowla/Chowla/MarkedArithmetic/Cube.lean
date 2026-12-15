module

public import Chowla.MarkedArithmetic.Collisions
public import Chowla.MarkedArithmetic.Centered
public import Chowla.Direct.Cyclic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators
variable {s D M : ℕ} [NeZero D]

lemma conj_real (j : ℕ) (x : ℝ) : conjugationPower j x = (x:ℂ) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [conjugationPower,ih]

lemma gowers_real (s : ℕ) (f : ZMod D → ℝ) :
    gowersNorm (s+1) (fun x => (f x:ℂ)) ^ (2^(s+1)) =
      𝔼 h : Fin (s+1) → ZMod D, 𝔼 x, ∏ ω : Vertex (s+1), f (x + cubeShift h ω) := by
  rw [gowersNorm_pow,← mixedGowersMoment_const,mixedGowersMoment_eq_expect_cube]
  simp only [mixedCubeProduct,conj_real,← Complex.ofReal_prod,expect_re,Complex.ofReal_re]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}
variable {P U H N L : ℝ}

def v (A : ι → Finset ℕ) (a : ℤ) (x : ℤ) : ℂ := centered A (a+x)

def pad (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) (x : ZMod D) : ℝ :=
  if x.val < M then centered A (a+x.val) else 0

lemma padded_v (A : ι → Finset ℕ) (M : ℕ) (a : ℤ) :
    Direct.padded D M (v A a) = (fun x : ZMod D => (pad A M a x:ℂ)) := by
  funext x
  unfold Direct.padded pad v
  split <;> simp

def cubeCost (s K n : ℕ) (U H N L d : ℝ) :=
  2^(2^s) * budget (2^s) K n U H N L d

omit [Fintype ι] [DecidableEq ι] in
lemma Data.cube_nonneg (h : Data A P U H N) (s K n : ℕ) (hL : 0 ≤ L)
    {d : ℝ} (hd : 0 ≤ d) : 0 ≤ cubeCost s K n U H N L d :=
  mul_nonneg (by positivity) (h.budget_nonneg _ _ _ hL hd)

omit [NeZero D] in
lemma val_diff (x y : ZMod D) (M : ℕ) (hx : x.val < M) (hy : y.val < M)
    (hM : (M:ℝ) ≤ Real.exp L) :
    (((x.val:ℤ)-y.val).natAbs:ℝ) ≤ Real.exp L :=
  le_trans (Nat.cast_le.mpr (show ((x.val:ℤ)-y.val).natAbs ≤ M by omega)) hM

lemma Data.cube_sum (h : Data A P U H N) {K : ℕ} (hK : 2^s*Fintype.card ι ≤ K) (hL : 0 ≤ L)
    (hM : (M:ℝ) ≤ Real.exp L) (a : ℤ) (n : ℕ) (g : Fin s → ZMod D) (x : ZMod D) :
    (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) ≤
      cubeCost s K n U H N L P⁻¹ + collisions g * cubeCost s K n U H N L 1 := by
  have h0 := h.cube_nonneg s K n hL zero_le_one
  have h1 := h.cube_nonneg s K n hL (inv_nonneg.mpr (zero_le_one.trans h.ppos))
  have h2 := mul_nonneg (collisions_nonneg g) h0
  by_cases hall : ∀ ω : Vertex s, (x + cubeShift g ω).val < M
  · let z (ω : Vertex s) : ℤ := (x + cubeShift g ω).val
    have he : (∑ t ∈ range n, ∏ ω : Vertex s, pad A M (a+t) (x + cubeShift g ω)) =
        centeredSum A z a n := by simp only [pad,hall,↓reduceIte,centeredSum,z]
    rw [he]
    apply (le_abs_self _).trans
    have hK' : Fintype.card (Vertex s × ι) ≤ K := by simpa using hK
    by_cases hi : Function.Injective (cubeShift g)
    · have hz : Function.Injective z := by
        intro i j hij
        apply hi
        apply add_left_cancel (a:=x)
        exact ZMod.val_injective _ (Int.ofNat_inj.mp hij)
      have hu := h.centered_distinct (card_vertex s).le hK' hL z hz
        (fun i j => val_diff _ _ M (hall i) (hall j) hM) a n
      rw [card_vertex] at hu
      exact hu.trans (le_add_of_nonneg_right h2)
    · have hu := h.centered_upper (R:=2^s) hK' hL z a n
      rw [card_vertex] at hu
      exact hu.trans ((le_mul_of_one_le_left h0 (collision_one hi)).trans
        (le_add_of_nonneg_left h1))
  · push Not at hall
    obtain ⟨ω,hω⟩ := hall
    have he (t : ℕ) : (∏ i : Vertex s, pad A M (a+t) (x + cubeShift g i)) = 0 :=
      prod_eq_zero (mem_univ ω) (ite_eq_right (not_lt.mpr hω))
    simp only [he,sum_const_zero]
    exact add_nonneg h1 h2

/-- Expected power on a cyclic group. The exceptional term costs at most
the number of ordered vertex pairs divided by the group size. -/
def powerCost (s K n D : ℕ) (P U H N L : ℝ) :=
  cubeCost s K n U H N L P⁻¹ +
    ((2:ℝ)^s * (2^s * (D:ℝ)⁻¹)) * cubeCost s K n U H N L 1

theorem Data.gowers_sum (h : Data A P U H N) {K : ℕ}
    (hK : 2^(s+1)*Fintype.card ι ≤ K) (hL : 0 ≤ L) (hM : (M:ℝ) ≤ Real.exp L)
    (a : ℤ) (n D : ℕ) [NeZero D] :
    (∑ t ∈ range n, gowersNorm (s+1) (Direct.padded D M (v A (a+t))) ^ (2^(s+1))) ≤
      powerCost (s+1) K n D P U H N L := by
  simp only [padded_v,gowers_real,← expect_sum_comm]
  let F (g : Fin (s+1) → ZMod D) := cubeCost (s+1) K n U H N L P⁻¹ +
    collisions g * cubeCost (s+1) K n U H N L 1
  apply le_trans (b:=𝔼 g : Fin (s+1) → ZMod D, F g)
  · apply expect_le_expect
    intro g _
    apply expect_le univ_nonempty
    intro x _
    exact h.cube_sum hK hL hM a n g x
  · unfold F powerCost
    rw [expect_add_distrib,Fintype.expect_const,← expect_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (expect_collisions _ _) (h.cube_nonneg _ _ _ hL zero_le_one))

end Chowla.MarkedArithmetic
