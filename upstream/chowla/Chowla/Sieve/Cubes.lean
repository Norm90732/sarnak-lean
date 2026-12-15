module

public import Chowla.Sieve.Transfer
public import OAI.Combinatorics.Progressions.Estimates.BooleanCubeProduct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Mixed moments of the block sieve on cyclic cubes -/

@[expose] public section
noncomputable section
open Finset OAI.Erdos3
open scoped BigOperators

namespace Chowla.Sieve

abbrev Vertex (s : ℕ) := Fin s → Bool

abbrev Cube (N s : ℕ) := (Fin s → ZMod N) × ZMod N

variable {N Q s : ℕ}

/-- Evaluation at a cube vertex, as an additive homomorphism. -/
def vertex (N : ℕ) (ω : Vertex s) : Cube N s →+ ZMod N where
  toFun x := x.2 + cubeShift x.1 ω
  map_zero' := by simp [cubeShift]
  map_add' x y := by
    have h (i : Fin s) : (if ω i then x.1 i + y.1 i else 0) =
        (if ω i then x.1 i else 0) + (if ω i then y.1 i else 0) := by split <;> simp
    simp only [cubeShift, Prod.fst_add, Prod.snd_add, Pi.add_apply, h, sum_add_distrib]
    abel

lemma vertex_apply (ω : Vertex s) (x : Cube N s) :
    vertex N ω x = x.2 + cubeShift x.1 ω := rfl

lemma vertex_surj (ω : Vertex s) : Function.Surjective (vertex N ω) := by
  intro x
  exact ⟨(0, x), by simp [vertex_apply, cubeShift]⟩

private lemma step_one (i : Fin s) (a : ZMod N) (ω : Vertex s) :
    cubeShift (fun j => if j = i then a else 0) ω = if ω i then a else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

lemma vertex_pair_surj (ω τ : Vertex s) (h : ω ≠ τ) :
    Function.Surjective ((vertex N ω).prod (vertex N τ)) := by
  intro z
  obtain ⟨i, hi⟩ : ∃ i, ω i ≠ τ i := not_forall.mp (fun h' => h (funext h'))
  cases ha : ω i <;> cases hb : τ i
  · exact (hi (ha.trans hb.symm)).elim
  · exact ⟨((fun j => if j = i then z.2 - z.1 else 0), z.1), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact ⟨((fun j => if j = i then z.1 - z.2 else 0), z.2), by
      simp [AddMonoidHom.prod_apply, vertex_apply, step_one, ha, hb]⟩
  · exact (hi (ha.trans hb.symm)).elim

variable {κ J : Type*} {q : κ → ℕ}

/-- The cylinder modulus only needs to bound each *step*. The loss
in shifting a vertex is at most the number of coordinates. -/
theorem cube_small_lifts [NeZero Q] (hq : ∀ p, 2 ≤ q p) (hd : ∀ p, q p ∣ Q)
    (N s : ℕ) : SmallLifts q univ (vertex (s := s) N) (vertex Q) (s+1) := by
  intro T y
  let D := ∏ p ∈ T, q p
  have hD : 0 < D := prod_pos fun p _ => by have := hq p; omega
  let u (a : ZMod Q) := a.val % D
  have hu (a : ZMod Q) : u a ≤ D := (Nat.mod_lt _ hD).le
  let t : Cube N s := (fun i => (u (y.1 i) : ZMod N), (u y.2 : ZMod N))
  refine ⟨t, fun ω _ => ?_⟩
  let a := u y.2 + ∑ i, if ω i then u (y.1 i) else 0
  refine ⟨a, ?_, ?_, ?_⟩
  · have hb : (∑ i, if ω i then u (y.1 i) else 0) ≤ s * D := by
      calc
        _ ≤ ∑ _ : Fin s, D := sum_le_sum fun i _ => by split; exact hu _; exact Nat.zero_le _
        _ = _ := by simp
    change u y.2 + _ ≤ (s + 1) * D
    rw [add_mul, one_mul]
    have := hu y.2
    omega
  · simp [a, vertex_apply, cubeShift, t]
  · intro p hp
    let C := ZMod.castHom (hd p) (ZMod (q p))
    have hres (z : ZMod Q) : (u z : ZMod (q p)) = C z := by
      simp only [u, C, ZMod.castHom_apply, ZMod.cast_eq_val]
      rw [ZMod.natCast_eq_natCast_iff]
      exact Nat.mod_mod_of_dvd z.val (dvd_prod_of_mem q hp)
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := hd p)]
    change _ = C (vertex Q ω y)
    simp [a, vertex_apply, cubeShift, hres]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp

/-- Error at a subset of t vertices of an s-cube. -/
def cubeError [Fintype J] (q : κ → ℕ) (B : J → Finset κ) (r : J → ℕ)
    (N s t : ℕ) : ℝ :=
  6 * (2 : ℝ)^s * (s+1) / N * expansionCost q B r t + modelError q B r t

variable [Fintype κ] [Fintype J] [NeZero N]

theorem cube_mixed (hq : ∀ p, 2 ≤ q p) (hc : ∀ i j, i ≠ j → (q i).Coprime (q j))
    (B : J → Finset κ) (r : J → ℕ) (hdis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (S : Finset (Vertex s)) (lo hi : ℕ) :
    |(𝔼 x : Cube N s, window univ lo hi (vertex N) x *
        ∏ ω ∈ S, majorant q B r (vertex N ω x).val) -
      (𝔼 x : Cube N s, window univ lo hi (vertex N) x)| ≤ cubeError q B r N s S.card := by
  let Q := ∏ p, q p
  have : NeZero Q := ⟨(show 0 < Q from prod_pos fun p _ => by have := hq p; omega).ne'⟩
  have hd (p : κ) : q p ∣ Q := dvd_prod_of_mem q (mem_univ p)
  have h := (cube_small_lifts hq hd N s).mixed
    (fun i _ => vertex_surj i) (fun i _ => vertex_surj i)
    (fun i _ j _ => vertex_pair_surj i j) hq hc hd (subset_univ S) lo hi B r hdis
  simpa [cubeError, Vertex, Fintype.card_fun] using h

end Chowla.Sieve
