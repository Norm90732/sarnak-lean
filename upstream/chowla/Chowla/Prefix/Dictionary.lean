module

public import Chowla.Prefix.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Reading all prefix dilations from a short dictionary

A record stores one common residue and three consecutive sliding words for
every bin prefix and possible divisor. The cardinality of the conditional
label type does not enter the estimate.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

namespace Family

variable {B : Type*} {ι : B → Type*} [Fintype B] [∀ b, Fintype (ι b)]
  {P : ℕ} (A : Family B ι P)

variable {K : ℕ} {C : B → Obs} {D : ∀ b, Finset (Fin (P * A.H b) → ℝ)}

private abbrev Record (K : ℕ) (D : ∀ b, Finset (Fin (P * A.H b) → ℝ)) :=
  Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))

private def record (K : ℕ) (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (X n : ℕ) : A.Record K D :=
  (⟨n % A.M, Nat.mod_lt _ A.hM⟩, fun b d k =>
    ⟨word (P*A.H b) (C b) X ((d.val+1)*n + k.val*(P*A.H b)), hD b X _⟩)

private def divisorIndex (hK : ∀ b, A.H b ≤ K) (b : B) (i : ι b) : Fin (3*K) :=
  ⟨A.d b i - 1, by
    have := A.d_pos b i
    have := A.d_hi b i
    have := (A.T_le b).trans (hK b)
    omega⟩

private def blockIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin 3 :=
  ⟨(A.d b i * v.val) / (P * A.H b), by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos hP (A.H_pos b))]
    calc
      A.d b i * v.val < A.d b i * P := Nat.mul_lt_mul_of_pos_left v.isLt (A.d_pos b i)
      _ ≤ (3 * A.H b) * P := Nat.mul_le_mul_right P <|
        (A.d_hi b i).trans (Nat.mul_le_mul_left _ (A.T_le b))
      _ = 3 * (P * A.H b) := by ring⟩

private def slotIndex (hP : 0 < P) (b : B) (i : ι b) (v : Fin P) : Fin (P*A.H b) :=
  ⟨(A.d b i * v.val) % (P * A.H b), Nat.mod_lt _ (Nat.mul_pos hP (A.H_pos b))⟩

private def decode (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (z : A.Record K D) (v : Fin P) : ℝ :=
  clip (∑ b, A.q b * ∑ i, A.w b i * (A.U b i (z.1.val + v.val) *
    (L (A.d b i) * (z.2 b (A.divisorIndex hK b i) (A.blockIndex hP b i v)).val
      (A.slotIndex hP b i v))))

private theorem decode_record (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) (X n : ℕ) :
    A.decode hP hK (A.record K hD X n) = word P (A.prediction C) X n := by
  funext v
  unfold decode word prediction
  apply congrArg clip
  refine sum_congr rfl fun b _ => congrArg (A.q b * ·) (sum_congr rfl fun i _ => ?_)
  dsimp only [record, divisorIndex, blockIndex, slotIndex, word]
  rw [A.U_mod b i _ _ ((Nat.mod_modEq n A.M).add_right v.val), Nat.sub_add_cancel (A.d_pos b i),
    Nat.add_assoc, Nat.div_add_mod', ← Nat.mul_add]

/-- Three sliding words per possible dilation suffice. No factor involving
the number of choices of the hidden labels occurs. -/
theorem slides_count (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      S.card ≤ A.M * ∏ b, (D b).card ^ (9*K) := by
  classical
  let S := univ.image (A.decode (D := D) hP hK)
  refine ⟨S, fun X n => mem_image.mpr ⟨A.record K hD X n, mem_univ _,
    A.decode_record hP hK hD X n⟩, ?_⟩
  refine card_image_le.trans ?_
  rw [card_univ]
  change Fintype.card (Fin A.M × ((b : B) → Fin (3*K) → Fin 3 → ↥(D b))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi]
  exact le_of_eq (congrArg (A.M * ·) (prod_congr rfl fun b _ => by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, ← pow_mul, show 3 * (3*K) = 9*K by omega]))

theorem slides_log (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b)) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      Real.log S.card ≤ Real.log A.M + ∑ b, 9 * (K : ℝ) * Real.log (D b).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_count hP hK hD
  have hs₀ : 0 < (S.card : ℝ) := by
    exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_, hS 0 0⟩)
  have hM : 0 < (A.M : ℝ) := Nat.cast_pos.mpr A.hM
  have hd (b : B) : 0 < ((D b).card : ℝ) := by
    exact_mod_cast card_pos.mpr (show (D b).Nonempty from ⟨_, hD b 0 0⟩)
  have hn (b : B) (_ : b ∈ univ) : ((D b).card : ℝ) ^ (9*K) ≠ 0 :=
    (pow_pos (hd b) _).ne'
  refine ⟨S, hS, (Real.log_le_log hs₀ (Nat.cast_le (α := ℝ) |>.mpr hs)).trans_eq ?_⟩
  simp only [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
  rw [Real.log_mul hM.ne' (prod_ne_zero_iff.mpr hn), Real.log_prod hn]
  simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]

/-- A numerical version of the prefix budget. One power of the largest
prefix length remains in reserve after the words are assembled. -/
theorem slides_budget (hP : 0 < P) (hK : ∀ b, A.H b ≤ K)
    (hD : ∀ b, Slides (P * A.H b) (C b) (D b))
    (hK₀ : 0 < K) (hB : Fintype.card B ≤ K)
    (hM : Real.log A.M ≤ (K : ℝ)^3) (hN : (K : ℝ)^4 ≤ (primes P).card)
    (hL : ∀ b, (K : ℝ)^3 * Real.log (D b).card ≤ (primes P).card) :
    ∃ S : Finset (Fin P → ℝ), Slides P (A.prediction C) S ∧
      (K : ℝ) * Real.log S.card ≤ 10 * (primes P).card := by
  obtain ⟨S, hS, hs⟩ := A.slides_log hP hK hD
  refine ⟨S, hS, (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_⟩
  let N : ℝ := (primes P).card
  have hpos : (0:ℝ) < K := Nat.cast_pos.mpr hK₀
  have hm : (K:ℝ) * Real.log A.M ≤ N :=
    (mul_le_mul_of_nonneg_left hM hpos.le).trans ((by ring : (K:ℝ) * K^3 = K^4).le.trans hN)
  have hc : (K:ℝ) * (∑ b, 9 * (K:ℝ) * Real.log (D b).card) ≤ 9 * N := by
    apply le_of_mul_le_mul_left _ hpos
    simp only [mul_sum]
    calc
      _ ≤ ∑ _b : B, 9 * N := sum_le_sum fun b _ => by
        convert mul_le_mul_of_nonneg_left (hL b) (by norm_num : (0:ℝ) ≤ 9) using 1
        ring
      _ = Fintype.card B * (9 * N) := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (K:ℝ) * (9 * N) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (by unfold N; positivity)
  rw [mul_add]
  exact (add_le_add hm hc).trans_eq (by unfold N; ring)

end Family

end Chowla.Prefix
