module

public import Chowla.Transport.Controlled
public import Chowla.Transport.Affine
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Transport down the full filtered trajectory group

The chain uses s(s+1) homogeneous quotients, including trivial ones.
Their number is independent of dimension. The exceptional budget is the
number of internal nodes times the single-step loss. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped BigOperators

namespace Chowla.Transport

variable {G : Type*} [Group G] {L : Action G} {B U V : Subgroup G}
    {loc loc' out : Bound G} {P T c c' m m' : ℕ}

theorem Step.mono (h : Step L B U V loc loc' out P T c m)
    (hc : c ≤ c') (hm : m ≤ m') : Step L B U V loc loc' out P T c' m' := by
  intro g hg
  obtain ⟨E, he, ht, S, hs, hS, hh⟩ := h g hg
  exact ⟨E, he, ht.trans (Nat.mul_le_mul_right _ hc), S, hs.trans hm, hS, hh⟩

def nodes (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 1 + m * nodes m n

lemma nodes_le (m n : ℕ) : nodes m n ≤ (m+1)^n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    rw [nodes, pow_succ]
    have h1 : 0 < (m+1)^n := by positivity
    nlinarith only [Nat.mul_le_mul_left m ih, show 1 ≤ (m+1)^n from h1]

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
    {F : NilpotentLieFiltration M s}

def remaining (s t k : ℕ) := (s-t)*(s+1)+k
def length (s : ℕ) := s*(s+1)

namespace Target

variable (A : Target F)

lemma flag_pad {t : ℕ} (ht : t ≤ s) : A.flag t (t+1) = A.flag t (s+1) := by
  ext g
  rw [A.mem_flag, A.mem_flag]
  have h (j : ℕ) : index t (t+1) j = index t (s+1) j := by
    unfold index
    split_ifs <;> omega
  simp only [cut, h]

variable {locs piece outer : ℕ → Bound (Orbit F)}

theorem chain (hs : 1 ≤ s)
    (hstep : ∀ t k, 1 ≤ t → t ≤ s → k ≤ s →
      Step (progression F) A.group (A.flag t (k+1)) (A.flag t k)
        (locs (remaining s t k + 1)) (locs (remaining s t k))
        (piece (remaining s t k)) P T c m)
    (hbase : outer 0 1 1)
    (hprod : ∀ n, n < length s → ∀ a r a' r', piece n a r → outer n a' r' →
      outer (n+1) (a*a') (r'*r)) :
    Factor (progression F) A.group ⊤ (locs (length s)) (outer (length s))
      P T (c * nodes m (length s)) (m^(length s)) := by
  let goal (n : ℕ) (W : Subgroup (Orbit F)) := Factor (progression F) A.group W
    (locs n) (outer n) P T (c * nodes m n) (m^n)
  have aux (n t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s+1)
      (hn : n = remaining s t k) : goal n (A.flag t k) := by
    induction n generalizing t k with
    | zero =>
      have hz : k = 0 := by unfold remaining at hn; omega
      have ht0 : t = s := by
        by_contra hne
        have : 0 < (s-t) * (s+1) := Nat.mul_pos (by omega) (by omega)
        unfold remaining at hn
        omega
      subst t
      subst k
      unfold goal
      rw [nodes, mul_zero, pow_zero]
      exact Factor.terminal _ _ _ _ _ hbase
    | succ n ih =>
      have inner (t k : ℕ) (ht : 1 ≤ t) (ht' : t ≤ s) (hk : k ≤ s)
          (hn : n = remaining s t k) : goal (n+1) (A.flag t (k+1)) := by
        have hsmall : n < length s := by
          have h : (s-t)*(s+1) + (s+1) ≤ s*(s+1) := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right _ (by omega)
          unfold remaining at hn
          unfold length
          omega
        have htail := ih t k ht ht' (by omega) hn
        have h := hstep t k ht ht' hk
        rw [← hn] at h
        unfold goal at htail ⊢
        rw [nodes, pow_succ', show c*(1 + m * nodes m n) =
            c + m * (c * nodes m n) by ring]
        exact h.compose htail (hprod n hsmall)
      cases k with
      | succ k => exact inner t k ht ht' (by omega) (Nat.succ.inj hn)
      | zero =>
        have hlt : t < s := by
          by_contra! he
          rw [remaining, Nat.sub_eq_zero_of_le he, zero_mul] at hn
          omega
        rw [A.flag_transition, A.flag_pad hlt]
        apply inner (t+1) s (by omega) hlt le_rfl
        unfold remaining at hn ⊢
        rw [show s-t = (s-(t+1))+1 by omega, Nat.succ_mul] at hn
        omega
  have hz : length s = remaining s 1 (s+1) := by
    unfold length remaining
    rw [← Nat.succ_mul, ← Nat.add_one, Nat.sub_add_cancel hs]
  have hf := aux (length s) 1 (s+1) le_rfl hs le_rfl hz
  rw [← A.flag_pad hs, A.flag_start] at hf
  exact hf

end Target
end Chowla.Transport
