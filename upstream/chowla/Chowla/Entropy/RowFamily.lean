module

public import Chowla.Entropy.RowResponse
public import Mathlib.Data.Fintype.Sum

/-! # Finite prime-row experiments

The sample space carries arbitrary real nonnegative probabilities. The
residue moduli can be any pairwise coprime integers at most twice the scale.
Word entries use natural number indices. A finite word can be extended by
zero outside its indexing interval. Only indices of the form `n / q i`
for `n < N` are read in the block calculations.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Chowla.Entropy.Row

/-- Prime rows on a block, with weight, entropy and word bounds. -/
structure Family (Ω I : Type*) where
  N : ℕ
  P : ℕ
  q : I → ℕ
  p : Ω → ℝ
  w : I → ℝ
  b : ∀ i, Ω → Fin (q i)
  a : I → Ω → ℕ → ℂ
  K : ℝ
  D : ℝ
  W : ℝ
  χ : ℝ

namespace Family

variable {Ω I R : Type*} (F : Family Ω I)

/-- The single-row word in the actual experiment. -/
def row (i : I) (x : Ω) (n : Fin F.N) : ℂ := response (F.b i) (F.a i) x n

/-- The observed alphabet plus a zero-word message for each residue. -/
abbrev Msg (i : I) := Set.range (joint (F.b i) (F.a i)) ⊕ Fin (F.q i)

/-- Encoding of the residue and the entire word. -/
def message (i : I) (x : Ω) : F.Msg i :=
  Sum.inl (Set.rangeFactorization (joint (F.b i) (F.a i)) x)

/-- Read the residue, including for the fallback word. -/
def read (i : I) : F.Msg i → Fin (F.q i) := Sum.elim (fun z => z.val.1) id

/-- Read the word, with zeros on the extra messages. -/
def word (i : I) : F.Msg i → ℕ → ℂ := Sum.elim (fun z => z.val.2) (fun _ _ => 0)

/-- Row including the divisibility multiplier, as a function of the message. -/
def value (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (F.word i)

/-- Divisibility multiplier, as a function of the message. -/
def mark (i : I) : F.Msg i → Fin F.N → ℂ := response (F.read i) (fun _ _ => 1)

variable [Fintype I]

/-- Error parameter with the number of rows and the actual overlap cap. -/
def ε : ℝ := rowError (Fintype.card I) (overlapCap F.N F.P) F.D F.χ

/-- Mixture of rows. -/
def B (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.row i x n

/-- Mixture of normalized divisibility indicators, viewed as a complex word. -/
def ν (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => (spike (F.b i x) n : ℂ)

variable [Fintype Ω] [DecidableEq R]

/-- Row evaluated by conditional expectation, zero on null events. -/
def CRow (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) : ℂ :=
  conditionalWord F.p G (F.b i) (F.a i) x n

/-- Mixture of the conditional rows. -/
def C (G : Ω → R) (x : Ω) (n : Fin F.N) : ℂ := cav F.w fun i => F.CRow G i x n

variable [DecidableEq I]

/-- Off-diagonal term in the row-pair identity. -/
def off : ℂ :=
  cav F.w fun j => cav F.w fun i => cav F.p fun x =>
    if i = j then 0 else pair (F.row i x) (F.row j x)

/-- The finite-message model of this experiment. -/
def model : Model Ω I F.Msg (fun i => Fin (F.q i)) where
  p := F.p
  w := F.w
  Y := F.message
  b := F.read
  d := fun _ => Sum.inr
  L := rowOverlap F.N F.q
  m := Fintype.card I
  A := overlapCap F.N F.P
  D := F.D
  χ := F.χ
  C := F.W

/-- Input assumptions. Only the upper half of the residue density bound is used. -/
structure Hyp : Prop where
  geo : Geometry F.N F.P F.q
  hp : ∀ x, 0 ≤ F.p x
  hp1 : ∑ x, F.p x = 1
  hw : ∀ i, 0 ≤ F.w i
  hw1 : ∑ i, F.w i = 1
  hwW : ∀ i, F.w i ≤ F.W / Fintype.card I
  hD : 1 ≤ F.D
  hχ : 0 ≤ F.χ
  hW : 0 ≤ F.W
  hK : 0 ≤ F.K
  he : F.ε ≤ 1
  ha : ∀ i x k, ‖F.a i x k‖ ≤ F.K
  hY : ∀ i, entropy F.p (joint (F.b i) (F.a i)) ≤ F.D
  hc : ∀ b, atom F.p (fun x i => F.b i x) b ≤ (1 + F.χ) / Fintype.card (∀ i, Fin (F.q i))

omit [Fintype Ω] in
lemma observed_values : F.model.observed F.value = F.B := rfl

omit [Fintype Ω] in
lemma observed_marks : F.model.observed F.mark = F.ν := by
  funext x n
  refine cav_congr fun i => ?_
  change response (F.read i) (fun _ _ => 1) (F.message i x) n = (spike (F.b i x) n : ℂ)
  rw [response, mul_one]
  rfl

lemma offDiag_eq : F.model.offDiag F.value = F.off := rfl

variable {F}

namespace Hyp

lemma model_hyp (h : F.Hyp) : F.model.Hyp := by
  have hI : Nonempty I := by
    by_contra! h₀
    have h₁ := h.hw1
    simp [sum_of_isEmpty] at h₁
  have hm : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  refine ⟨h.hp, h.hp1, h.hw, h.hw1, h.hwW, hm, one_le_overlapCap .., h.hD, h.hχ,
    h.hW, h.he, ?_, h.hc, (fun _ _ => rfl), rowOverlap_diag F.N F.q, rowOverlap_symm F.N F.q,
    rowOverlap_nonneg F.N F.q, h.geo.bound, h.geo.mean⟩
  intro i
  refine le_trans (le_of_eq ?_) (h.hY i)
  apply entropy_congr
  intro x y
  change F.message i x = F.message i y ↔ _
  simp [message]

lemma word_bound (h : F.Hyp) (i : I) (y : F.Msg i) (k : ℕ) : ‖F.word i y k‖ ≤ F.K := by
  cases y with
  | inl z =>
    obtain ⟨x, hx⟩ := z.property
    change ‖z.val.2 k‖ ≤ _
    rw [← hx]
    exact h.ha i x k
  | inr _ => simpa [word] using h.hK

lemma conditional_values (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) :
    F.model.meanRow G F.value i x = F.CRow G i x := by
  funext n
  exact aux_response_conditional h.hp G (F.message i) (b := F.read i) (d := Sum.inr)
    (a := F.word i) (h.geo.hq i) (fun _ _ => rfl) x n

lemma predicted_values (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.value = F.C G := by
  funext x n
  exact cav_congr fun i => congrFun (h.conditional_values G i x) n

lemma conditional_bound (h : F.Hyp) (G : Ω → R) (i : I) (x : Ω) (n : Fin F.N) :
    ‖F.CRow G i x n‖ ≤ F.K := by
  rw [← h.conditional_values]
  exact aux_response_le (h.geo.hq i) (b := F.read i) (d := Sum.inr)
    (fun _ => rfl) (prob_nonneg (A := F.message i) (G := G) h.hp x) (h.word_bound i) n

lemma predicted_marks (h : F.Hyp) (G : Ω → R) :
    F.model.predicted G F.mark = fun _ _ => 1 := by
  funext x n
  refine (cav_congr (g := fun _ => 1) fun i => ?_).trans (cav_const h.hw1 _)
  change cav (replaceLaw (prob F.p G (F.message i) x) (F.read i) Sum.inr (uniformLaw _))
    (fun y => response (F.read i) (fun _ _ => 1) y n) = 1
  simp only [response, mul_one, cav_ofReal]
  rw [aux_spike (h.geo.hq i) (fun _ => rfl), Complex.ofReal_one]

lemma distinct_bound (h : F.Hyp) (i j : I) (z : F.Msg i × F.Msg j) :
    ‖Model.distinctPair F.value i j z‖ ≤ F.K ^ 2 * F.model.K i j z := by
  change ‖if i = j then (0 : ℂ) else pair (F.value i z.1) (F.value j z.2)‖ ≤
    F.K ^ 2 * rowOverlap F.N F.q i j (F.read i z.1) (F.read j z.2)
  by_cases hij : i = j
  · simp [rowOverlap, hij]
  simp only [rowOverlap, ite_eq_right hij]
  exact response_pair_le (b := F.read i) (b' := F.read j) (h.word_bound i)
    (h.word_bound j) z.1 z.2

end Hyp
end Family
end Chowla.Entropy.Row

