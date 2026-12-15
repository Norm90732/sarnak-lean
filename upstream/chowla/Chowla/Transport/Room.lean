module

public import Chowla.Transport.Envelope
public import Chowla.Transport.Images
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Converting the transport scales to the lower log-P condition -/

@[expose] public section
noncomputable section
open OAI.Erdos3

namespace Chowla.Transport

lemma Cost.cap (B : ℕ) : Cost (fun u => Transport.cap B u.p) := by
  refine ⟨(Polynomial.X + Polynomial.C B)^B + 1, fun u => ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Nat.coe_castRingHom]
  exact ceil_exp_le_exp_add_one (pow_nonneg (add_nonneg u.hp (Nat.cast_nonneg _)) _)

lemma Cost.exp : Cost (fun u => ⌈Real.exp u.p⌉₊) := by
  refine ⟨Polynomial.X + 1, fun u => ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X]
  exact ceil_exp_le_exp_add_one u.hp

def repeatCount (R : ℕ) (u : ℝ) := R + ⌈Real.exp u⌉₊

def roomSize (s w R B : ℕ) (u : ℝ) :=
  let X := cap B u
  let W := (repeatCount R u * X)^w
  X + W + ((2^s+1)*W*X^2) + 1

lemma room_cost (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
      ((roomSize s w R B u : ℕ):ℝ)^20 ≤ Real.exp ((u+C)^C) := by
  have hX := Cost.cap B
  have hW := (((Cost.const R).add Cost.exp).mul hX).pow w
  have hr : Cost (fun v => roomSize s w R B v.p) :=
    ((hX.add hW).add (((Cost.const (2^s+1)).mul hW).mul (hX.pow 2))).add (Cost.const 1)
  obtain ⟨C,hC,h⟩ := (hr.pow 20).bound
  refine ⟨C,hC,?_⟩
  intro u hu
  let v : Data := ⟨0,0,0,u,hu,by simpa using hu,by simp [Real.exp_nonneg],by simp [Real.exp_nonneg]⟩
  rw [← Nat.cast_pow]
  exact h v

lemma two_pow_of_le_log {P W : ℕ} (hw : 0 < W) (hl : (W:ℝ) ≤ Real.log P) :
    2^W ≤ P := by
  have hp : 0 < (P:ℝ) := by
    by_contra! hn
    have hp := le_antisymm hn (Nat.cast_nonneg _)
    rw [hp,Real.log_zero] at hl
    exact (Nat.cast_pos.mpr hw).not_ge hl
  have h : (2:ℝ)^W ≤ P := by
    calc
      _ ≤ Real.exp 1 ^ W :=
        pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)]) _
      _ = Real.exp W := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ _ := (Real.exp_le_exp.mpr hl).trans_eq (Real.exp_log hp)
  exact_mod_cast h

lemma finite_room (s w R B : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      cap B u ≤ cap C u ∧ 2^((repeatCount R u*cap B u)^w) ≤ P ∧ 1 ≤ (H:ℝ) ∧
      ((2:ℝ)^s+1)*((repeatCount R u*cap B u : ℕ):ℝ)^w*(cap B u:ℝ)^2 < H := by
  obtain ⟨C,hC,h⟩ := room_cost s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he
  let X := cap B u
  let W := (repeatCount R u*X)^w
  let Y := roomSize s w R B u
  have hX : 0 < X := cap_pos _ _
  have hT : 0 < repeatCount R u := (show 0 < ⌈Real.exp u⌉₊ from one_le_ceil_exp u).trans_le (Nat.le_add_left _ _)
  have hW : 0 < W := pow_pos (Nat.mul_pos hT hX) w
  have hY : Y = X + W + (2^s+1)*W*X^2 + 1 := rfl
  have hy : Y ≤ Y^20 := le_self_pow₀ (by omega) (by decide)
  have hb : Y^20 ≤ cap C u :=
    (Nat.cast_le (α := ℝ)).mp (by rw [Nat.cast_pow]; exact (h u hu).trans (Nat.le_ceil _))
  have h₀ : (Y:ℝ)^20 ≤ H₀ := (h u hu).trans he
  have h₁ : Y^20 ≤ H₀ := by exact_mod_cast h₀
  have h₂ : (Y:ℝ) ≤ Real.log P := by
    have h' := Real.rpow_le_rpow (by positivity) h₀ (show 0 ≤ (1/20:ℝ) by norm_num)
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg _), show ((20:ℕ):ℝ)*(1/20) = 1 by
      norm_num, Real.rpow_one] at h'
    exact h'.trans hl
  refine ⟨(show X ≤ Y by omega).trans (hy.trans hb),
    two_pow_of_le_log hW ((Nat.cast_le.mpr (show W ≤ Y by omega)).trans h₂), ?_, ?_⟩
  · exact_mod_cast (show 1 ≤ H by omega)
  · have : (2^s+1)*W*X^2 < H := by omega
    unfold W X at this
    exact_mod_cast this

end Chowla.Transport
