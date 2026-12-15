module

public import Chowla.LocalSieve.Cells
public import Chowla.LocalSieve.Intervals
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform comparison along a fixed trajectory

We maximize the real part on each occupied cell after choosing the test.
This bounds the local mean from above. Consequently the endpoint error
is charged only to the full interval, where its mass is deterministic.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Chowla.Law Chowla.Minimax
open scoped BigOperators
namespace Chowla.LocalSieve

variable {ι X : Type*} {N J Q p P : ℕ} {r τ ε : ℝ}

/-- A partition of the trajectory into cells with a given diameter. -/
def Cover (N : ℕ) (d : X → X → ℝ) (traj : ℕ → X) (y : ℕ → ι) (r : ℝ) : Prop :=
  ∀ n < N, ∀ m < N, y n = y m → d (traj n) (traj m) ≤ r

/-- Cell of a trajectory position, including the real mesh and the
residue modulo the selected period a+1. -/
def key (N : ℕ) (hJ : 0 < J) (y : ℕ → ι) (a : Fin Q) (n : ℕ) :
    ι × Fin J × Fin Q :=
  (y n, grid N hJ n, ⟨n % (a.val+1), (Nat.mod_lt _ (Nat.succ_pos _)).trans_le a.isLt⟩)

private theorem majorant (c : ℕ → ι) (f : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1) :
    ∃ w : ι → ℝ, (∀ i, |w i| ≤ 1) ∧
    ∀ n < N, f n ≤ w (c n) ∧ ∃ m < N, c n = c m ∧ w (c n) = f m := by
  classical
  have h (i : ι) : ∃ t : ℝ, |t| ≤ 1 ∧ ∀ n < N, c n = i →
      f n ≤ t ∧ ∃ m < N, c n = c m ∧ t = f m := by
    let S := (range N).filter (fun n => c n = i)
    by_cases hs : S.Nonempty
    · obtain ⟨m,hm,hm'⟩ := exists_max_image S f hs
      have hmN := mem_range.mp (mem_filter.mp hm).1
      exact ⟨f m, hf m hmN, fun n hn he =>
        ⟨hm' _ (mem_filter.mpr ⟨mem_range.mpr hn,he⟩), m, hmN,
          he.trans (mem_filter.mp hm).2.symm, rfl⟩⟩
    · exact ⟨0,by norm_num, fun n hn he =>
        (hs ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,he⟩⟩).elim⟩
  choose w hw hw' using h
  exact ⟨w,hw,fun n hn => hw' (c n) n hn rfl⟩

private theorem compare_cells [Fintype ι] [DecidableEq ι] (b : Fin p)
    (c : ℕ → ι) (f B : ℕ → ℝ) (hf : ∀ n < N, |f n| ≤ 1)
    (hc : ∀ n < N, ∀ m < N, c n = c m → f m - f n ≤ B n)
    (hv : variation N c b ≤ τ) :
    error N f b ≤ τ + (𝔼 n ∈ range N, B n) := by
  obtain ⟨w,hw,h⟩ := majorant c f hf
  have hu : (𝔼 i ∈ range (length N b), f (b.val+p*i)) ≤
      𝔼 i ∈ range (length N b), w (c (b.val+p*i)) :=
    expect_le_expect fun i hi => (h _ (lt_length.mp (mem_range.mp hi))).1
  have ht : (𝔼 n ∈ range N, w (c n)) - (𝔼 n ∈ range N, f n) ≤
      𝔼 n ∈ range N, B n := by
    rw [← expect_sub_distrib]
    refine expect_le_expect fun n hn => ?_
    obtain ⟨m,hm,he,hf⟩ := (h n (mem_range.mp hn)).2
    rw [hf]
    exact hc n (mem_range.mp hn) m hm he
  have hw' := (abs_le.mp ((error_weighted N c b w hw).trans hv)).2
  unfold error at hw' ⊢
  linarith only [hu,ht,hw']

/-- Deterministic cost of the mesh, trajectory cover, and endpoints. -/
def approximation (N Q J : ℕ) (r : ℝ) : ℝ :=
  Q * (1/(J : ℝ) + r) + 2*(Q * (1/(J : ℝ) + 1/(N : ℝ)))

variable {d : X → X → ℝ} {traj : ℕ → X} {y : ℕ → ι}

private theorem allowed_compare [Fintype ι] [DecidableEq ι]
    (hN : 0 < N) (hJ : 0 < J) (hr : 0 ≤ r) (cov : Cover N d traj y r)
    (b : Fin p) (hv : ∀ a : Fin Q, variation N (key N hJ y a) b ≤ τ)
    {F : ℕ → X → ℂ} (hF : Allowed N Q d F) :
    error N (fun n => (F n (traj n)).re) b ≤ τ + approximation N Q J r := by
  obtain ⟨hf, q, hq, hq', c, hc, hL⟩ := hF
  let a : Fin Q := ⟨q-1, by omega⟩
  have ha : a.val + 1 = q := Nat.sub_add_cancel hq
  let f := fun n => (F n (traj n)).re
  have hf' (n : ℕ) (hn : n < N) : |f n| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hf n hn _)
  let A := Q * (1/(J : ℝ) + r)
  let B (n : ℕ) := A + 2 * (if grid N hJ n ∈ boundaries N hJ c then (1:ℝ) else 0)
  have hA : 0 ≤ A := by unfold A; positivity
  have hB (n : ℕ) (hn : n < N) (m : ℕ) (hm : m < N)
      (he : key N hJ y a n = key N hJ y a m) : f m - f n ≤ B n := by
    unfold B
    split
    next =>
      linarith only [hA, (abs_le.mp (hf' n hn)).1, (abs_le.mp (hf' m hm)).2]
    next hg =>
      obtain ⟨hy,ht⟩ := Prod.mk.inj he
      obtain ⟨hmesh,hr'⟩ := Prod.mk.inj ht
      have hq' : n % q = m % q := by
        rw [← ha]
        exact congrArg Fin.val hr'
      have he' := agree_off_boundaries hJ c hc hn hm hmesh hg
      rw [mul_zero,add_zero]
      calc
        _ ≤ ‖F m (traj m) - F n (traj n)‖ :=
          Complex.re_le_norm (F m (traj m) - F n (traj n))
        _ ≤ _ := (hL m hm n hn he'.symm hq'.symm _ _).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (grid_width hJ hm hn hmesh.symm) (cov m hm n hn hy.symm))
            (Nat.cast_nonneg _))
  apply (compare_cells b _ f B hf' hB (hv a)).trans
  apply add_le_add le_rfl
  unfold B
  rw [expect_add_distrib, expect_const (nonempty_range_iff.mpr hN.ne'), ← mul_expect]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (boundary_mass hN hJ c) (by norm_num))

/-- A simple upper bound on the total exceptional fraction. -/
def price (P N Q J C : ℕ) (τ : ℝ) : ℝ :=
  Q * ((C * ((J : ℝ)*Q)) * cost P N τ)

/-- A single set of exceptional lines works for all the test families.
Only the trajectory and the mesh are fixed in advance. -/
theorem comparison [Fintype ι] (hN : 0 < N) (hPN : 2*P ≤ N)
    (hJ : 0 < J) (hτ : 0 < τ) (hr : 0 ≤ r) (cov : Cover N d traj y r) (Q : ℕ) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ price P N Q J (Fintype.card ι) τ ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + (τ + approximation N Q J r) := by
  classical
  obtain ⟨E,he,hgood⟩ := simultaneous hN hPN (key (Q := Q) N hJ y) hτ
  refine ⟨E, ?_, fun p b hb F hF => ?_⟩
  · simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, price] using he
  · have hu := allowed_compare hN hJ hr cov b (hgood p b hb) hF
    unfold error at hu
    exact (sub_le_iff_le_add'.mp hu)

theorem approximation_le (hJ : 0 < J) (hJN : J ≤ N)
    (hmesh : 20*(Q : ℝ) ≤ ε*J) (hr : 4*Q*r ≤ ε) :
    approximation N Q J r ≤ ε/2 := by
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ
  have hm : 20 * (Q * (1/(J : ℝ))) ≤ ε := by
    rw [← mul_assoc, ← mul_div_assoc, mul_one, div_le_iff₀ hJ']
    exact hmesh
  have ht := mul_le_mul_of_nonneg_left
    (one_div_le_one_div_of_le hJ' (Nat.cast_le.mpr hJN)) (Nat.cast_nonneg Q)
  unfold approximation
  linarith only [hm,hr,ht]

/-- Base case of the local-to-global lift argument. When the kernel has
dimension zero, the fixed trajectory is the unique lift and every local
lift is its restriction. The inverse tolerance is 1/ε. -/
theorem zero_kernel [Fintype ι] (hPN : 2*P ≤ N) (hε : 0 < ε)
    (hJ : 0 < J) (hJN : J ≤ N) (hmesh : 20*(Q : ℝ) ≤ ε*J)
    (hr : 0 ≤ r) (hd : 4*Q*r ≤ ε) (cov : Cover N d traj y r)
    (hcost : price P N Q J (Fintype.card ι) (ε/2) ≤ ε) :
    ∃ E : Exceptions (primes P), fraction (primes P).card E ≤ ε ∧
      ∀ p : primes P, ∀ b : Fin p.val, b ∉ E p → ∀ F : ℕ → X → ℂ, Allowed N Q d F →
        (𝔼 i ∈ range (length N b), (F (b.val+p.val*i) (traj (b.val+p.val*i))).re) ≤
          (𝔼 n ∈ range N, (F n (traj n)).re) + ε := by
  obtain ⟨E,he,h⟩ := comparison (hJ.trans_le hJN) hPN hJ (half_pos hε) hr cov Q
  exact ⟨E, he.trans hcost, fun p b hb F hF =>
    (h p b hb F hF).trans (add_le_add le_rfl
      ((add_le_add le_rfl (approximation_le hJ hJN hmesh hd)).trans_eq (add_halves _)))⟩

end Chowla.LocalSieve
