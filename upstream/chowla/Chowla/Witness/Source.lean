module

public import Chowla.Witness.Parameters
public import Chowla.Minimax.Small
import Mathlib.Tactic.Linarith

/-! # Full-interval witnesses with a fixed source of local tests

Both detection orders are selected before the stage. The resulting
complexity bound is uniform in the number of completed stages.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Classical
open OAI.Erdos3 Chowla.Extract Chowla.Reverse Chowla.Law

namespace Chowla.Witness

open Chowla.Raise Chowla.Minimax

open Real

variable {s : ℕ} {A : Wave.Source} {G : TestFamily}

private theorem inverse_order (h : InverseFamily G) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
      Sieve.InverseOn k N (exp (-t)) (exp (-((t+b)^b))) (G (k-1) ((t+b)^b)) := by
  obtain ⟨b,hb,hi⟩ := h.inverse (k-1) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hi
  exact ⟨b,hb,hi⟩

private theorem inverse_stages (hs : 1 ≤ s) (h : InverseFamily G) :
    ∃ b : ℕ, ∀ j : ℕ, ∃ d : ℕ, 2 ≤ d ∧ d ≤ b ∧
      ∀ t : ℝ, 2 ≤ t → ∀ N : ℕ, 0 < N →
        Sieve.InverseOn (stageOrder (s+1) j) N (exp (-t)) (exp (-((t+d)^d)))
          (G (stageOrder (s+1) j-1) ((t+d)^d)) := by
  obtain ⟨b₀,h₀,i₀⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 0)
  obtain ⟨b₁,h₁,i₁⟩ := inverse_order h (stageOrder_ge_two (by omega : 2 ≤ s+1) 1)
  refine ⟨b₀+b₁,?_⟩
  intro j
  by_cases hj : j = 0
  · subst j
    exact ⟨b₀,h₀,by omega,i₀⟩
  · refine ⟨b₁,h₁,by omega,?_⟩
    have he : stageOrder (s+1) j = stageOrder (s+1) 1 := by simp [stageOrder,hj]
    rw [he]
    exact i₁

/-- A full-interval witness of bounded complexity, with an arbitrary positive
    stage count or the first stage, for the reciprocal weights. -/
theorem source (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      ∃ q : ℝ, 2 ≤ q ∧ q ≤ (z+C)^C ∧
        Minimax.Witness A.system P (B*H) (reciprocal P)
          (tests (B*H) (G (stageOrder (s+1) j - 1) q)) (exp (-z)) (exp (-q)) := by
  obtain ⟨c,hc,hd⟩ := hA.direct
  obtain ⟨a,ha,hf⟩ := high_family (Nat.succ_pos s) hc
  obtain ⟨b,hb⟩ := inverse_stages hs hi
  obtain ⟨C,hC,hscale⟩ := source_scale c b ha
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh h₀ hB hP hcap
  obtain ⟨d,hd₀,hdb,hinv⟩ := hb j
  obtain ⟨ht,ht',hq,hq'⟩ := hscale hz hd₀ hdb
  let p := 5*z+c
  let t := (p+a)^a
  let q := (t+1+d)^d
  have hp : (c:ℝ) ≤ p := by unfold p; linarith
  have hp' : 0 ≤ p := (Nat.cast_nonneg c).trans hp
  have he : exp t ≤ H₀ := (exp_le_exp.mpr ht').trans h₀
  have hhigh : High A.integer P (B*H) (reciprocal P) (stageOrder (s+1) j)
      (exp (-z)) (exp (-t)) :=
    hf hp' hh he hB hP (exp_pos (2*z)) (fun _ => Levels.Band.weight_nonneg _ _)
      hcap (hd p hp) (exp_pairing_budget c hz)
  have hH₀ : 0 < H₀ := Nat.cast_pos.mp ((exp_pos t).trans_le he)
  have hB' : 0 < B := lt_of_lt_of_le (by positivity) hB
  have hN : 0 < B*H := by rw [hh]; positivity
  refine ⟨q,hq,hq', hhigh.witness ?_⟩
  intro f hfu hn
  refine hinv (t+1) (by change 2 ≤ t at ht; linarith) (B*H) hN f hfu ?_
  exact lt_of_lt_of_le (exp_lt_exp.mpr (by linarith : -(t+1) < -t)) hn

/-- When the test family is nested in its complexity parameter, a single
    prescribed complexity suffices. -/
theorem source_mono (hA : Chowla.Direct.SourceBounds s A) (hs : 1 ≤ s) (hi : InverseFamily G)
    (hmono : ∀ k : ℕ, ∀ {q r : ℝ}, 2 ≤ q → q ≤ r → ∀ f, G k q f → G k r f) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {B H H₀ j : ℕ} {P : Finset ℕ} {z : ℝ},
      100 ≤ z → H = H₀*B^j → exp ((z+C)^C) ≤ H₀ → H₀^2 ≤ B →
      P ⊆ primes B → (∀ p, ((primes B).card:ℝ) * reciprocal P p ≤ exp (2*z)) →
      Minimax.Witness A.system P (B*H) (reciprocal P)
        (tests (B*H) (G (stageOrder (s+1) j - 1) ((z+C)^C))) (exp (-z)) (exp (-((z+C)^C))) := by
  obtain ⟨C,hC,h⟩ := source hA hs hi
  refine ⟨C,hC,?_⟩
  intro B H H₀ j P z hz hh hh₀ hB hP hcap
  obtain ⟨q,hq,hq',hw⟩ := h hz hh hh₀ hB hP hcap
  intro v hv f hfu hp
  obtain ⟨g,⟨u,hu,hgu⟩,hg⟩ := hw v hv f hfu hp
  exact ⟨g,⟨u,hmono _ hq hq' u hu,hgu⟩, (exp_le_exp.mpr (neg_le_neg hq')).trans hg⟩

end Chowla.Witness
