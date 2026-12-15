module

public import Chowla.Lift.Arithmetic
public import Chowla.Lift.Fresh

/-! # Unequal-product loops and rational approximations at every vertex -/

@[expose] public section

namespace Chowla.Lift

open Finset

variable {α : Type*} {d i l : ℕ} {M ε : ℝ} {φ : α → ℝ}
  {E : Edges α} {P : Finset ℕ} {V : Finset α} {x : α}

/-- Congruences along the retained edge set. Real representatives of all
frequencies may be chosen independently. -/
def Phase (E : Edges α) (φ : α → ℝ) (d : ℕ) (ε : ℝ) : Prop :=
  ∀ ⦃x y : α⦄ ⦃p q : ℕ⦄, (p,q) ∈ E x y →
    Near ((q : ℝ)^d * φ x - (p : ℝ)^d * φ y) ε

/-- Product bounds and the accumulated congruence of one path. -/
structure Record (V : Finset α) (φ : α → ℝ) (d : ℕ) (ε M : ℝ)
    (x : α) (i : ℕ) (u : State α) : Prop extends Valid V i u where
  first : (u.2.1 : ℝ)^d ≤ M^i
  second : (u.2.2 : ℝ)^d ≤ M^i
  phase : Near ((u.2.2 : ℝ)^d * φ x - (u.2.1 : ℝ)^d * φ u.1) (i * M^i * ε)

theorem record_initial (hx : x ∈ V) : Record V φ d ε M x 0 (x,1,1) := by
  refine ⟨valid_initial hx, ?_, ?_, Near.of_abs ?_⟩ <;> simp

section Finite
variable [DecidableEq α]

theorem record_advance (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    {u z : State α} (hu : Record V φ d ε M x i u) (hz : z ∈ fresh E V u) :
    Record V φ d ε M x (i+1) (advance u z) := by
  obtain ⟨y,p,q⟩ := z
  have he := (mem_fresh.mp hz).2.1
  obtain ⟨hp',hq'⟩ := hE.labels he
  have h1 := hp p hp'
  have h2 := hp q hq'
  have hM0 : 0 ≤ M := by linarith
  refine ⟨valid_advance hE hu.toValid hz, ?_, ?_, ?_⟩
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.first h1 (by positivity) (by positivity)
  · dsimp [advance]
    rw [Nat.cast_mul, mul_pow, pow_succ]
    exact mul_le_mul hu.second h2 (by positivity) (by positivity)
  · have h := (hu.phase.pow_mul q d).add ((hφ he).pow_mul u.2.1 d)
    dsimp [advance]
    rw [Nat.cast_mul, Nat.cast_mul, mul_pow, mul_pow]
    refine Near.mono ?_ ?_ (ε := (q : ℝ)^d * (i * M^i * ε) + (u.2.1 : ℝ)^d * ε)
    · convert h using 1
      ring
    · rw [Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ ≤ M * (i * M^i * ε) + M^i * (M * ε) := by
          exact add_le_add (mul_le_mul_of_nonneg_right h2 (by positivity))
            (mul_le_mul hu.first (le_mul_of_one_le_left hε hM) hε (by positivity))
        _ = _ := by ring

theorem many_records (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hx : x ∈ V)
    (hi : i ≤ l) : ∃ s : Finset (State α), P.card^i ≤ s.card ∧
      ∀ u ∈ s, Record V φ d ε M x i u := by
  induction i with
  | zero =>
    refine ⟨{(x,1,1)}, by simp, ?_⟩
    simp only [mem_singleton, forall_eq]
    exact record_initial hx
  | succ i ih =>
    obtain ⟨s,hsize,hs⟩ := ih (by omega)
    refine ⟨(extensions E V s).image endState, ?_, ?_⟩
    · rw [pow_succ]
      exact (Nat.mul_le_mul_right _ hsize).trans
        (grow hE hdeg (fun u hu => (hs u hu).toValid) (by omega))
    · intro z hz
      obtain ⟨⟨u,t⟩,h,rfl⟩ := mem_image.mp hz
      exact record_advance hE hφ hε hM hp (hs u (mem_sigma.mp h).1) (mem_sigma.mp h).2

end Finite

theorem approx_diff {a b : ℕ} {x C : ℝ} (hab : a ≠ b)
    (ha : (a : ℝ) ≤ C) (hb : (b : ℝ) ≤ C)
    (h : Near (((a : ℝ) - b) * x) ε) :
    ∃ r : ℚ, (r.den : ℝ) ≤ C ∧ |x - r| ≤ ε := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h' : Near (((b-a : ℕ) : ℝ) * x) ε := by
      rw [Nat.cast_sub hlt.le]
      convert h.neg using 1
      ring
    obtain ⟨r,hr,hx⟩ := h'.approx (Nat.sub_pos_of_lt hlt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans hb, hx⟩
  · rw [← Nat.cast_sub hgt.le] at h
    obtain ⟨r,hr,hx⟩ := h.approx (Nat.sub_pos_of_lt hgt)
    exact ⟨r, (Nat.cast_le.mpr (hr.trans (Nat.sub_le _ _))).trans ha, hx⟩

theorem close_loop (hd : 0 < d) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    {u v : State α} (hu : Record V φ d ε M x l u) (hv : Record V φ d ε M x l v)
    (he : u.1 = v.1) (hne : u.2.1 * v.2.2 ≠ v.2.1 * u.2.2) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  have hne' : (u.2.1 * v.2.2)^d ≠ (v.2.1 * u.2.2)^d :=
    fun h => hne ((pow_left_inj₀ (Nat.zero_le _) (Nat.zero_le _) hd.ne').mp h)
  apply approx_diff hne'
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hu.first hv.second (by positivity) (by positivity)
  · rw [Nat.cast_pow, Nat.cast_mul, mul_pow, sq]
    exact mul_le_mul hv.first hu.second (by positivity) (by positivity)
  · have h := (hv.phase.pow_mul u.2.1 d).sub (hu.phase.pow_mul v.2.1 d)
    rw [he] at h
    have hle : (u.2.1 : ℝ)^d * (l * M^l * ε) + (v.2.1 : ℝ)^d * (l * M^l * ε)
        ≤ 2 * l * (M^l)^2 * ε := by
      calc
        _ ≤ M^l * (l * M^l * ε) + M^l * (l * M^l * ε) :=
          add_le_add (mul_le_mul_of_nonneg_right hu.first (by positivity))
            (mul_le_mul_of_nonneg_right hv.first (by positivity))
        _ = _ := by ring
    convert h.mono hle using 1
    push_cast
    ring

/-- The unequal-product loop estimate. Counting states loses at most (i+1)^2
per step, without explicitly enumerating the (i!)^2 orderings of a pair of
products. -/
theorem rational_of_walks [DecidableEq α]
    (hE : Labelling E P) (hφ : Phase E φ d ε)
    (hd : 0 < d) (hε : 0 ≤ ε) (hM : 1 ≤ M) (hp : ∀ p ∈ P, (p : ℝ)^d ≤ M)
    (hdeg : ∀ y ∈ V, capacity l P.card ≤ (row E V y).card) (hsize : V.card < P.card^l)
    (hx : x ∈ V) :
    ∃ r : ℚ, (r.den : ℝ) ≤ (M^l)^2 ∧
      |φ x - r| ≤ 2 * l * (M^l)^2 * ε := by
  obtain ⟨s,hn,hs⟩ := many_records hE hφ hε hM hp hdeg hx le_rfl
  obtain ⟨u,hu,v,hv,he,hne⟩ := collision hsize (fun z hz => (hs z hz).toValid) hn
  exact close_loop hd hε (by linarith) (hs _ hu) (hs _ hv) he hne

end Chowla.Lift
