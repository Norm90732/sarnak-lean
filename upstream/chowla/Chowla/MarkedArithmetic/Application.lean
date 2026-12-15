module

public import Chowla.MarkedArithmetic.Tests
public import Chowla.MarkedArithmetic.Criteria
public import Chowla.MarkedArithmetic.Windows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Chowla.Levels

variable {i n M d C : ℕ} {P U H N L r p B : ℝ}

/-- In the original range the caller may use D=2*M and this automatic
choice of higher moment. -/
theorem Range.feasible (w : Range i n P U H N L r)
    (ht : Tests (2^(d+1)) C p B r)
    (hP : exp (exp r/r) ≤ P) (hpM : P ≤ M) (hm : (M:ℝ) ≤ exp L) :
    Feasible d C i (2^(d+1)*i) M (2*M) n (highOrder (2^(d+1)) C p B) p B P U H N L := by
  exact (w.test_envelope ht).feasible ht.exponent ht.period hpM hm
    ((exp_le_exp.mpr ht.power_bound).trans hP) le_rfl ht.high

variable {S T : Finset ℕ} {Y Z : ℝ}

theorem BandBounds.slide_nu (h : BandBounds S P Y H) (j d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range j n P 2 H (2*Y) L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℕ) (f : ℕ → ℕ → ℂ), (∀ x ∈ Ico a (a+n), AllowedOn d c M p B x (f x)) →
      (∑ x ∈ Ico a (a+n), ‖∑ i ∈ range M, ((Band.ν S j (x+i)-1:ℝ):ℂ)*f x (x+i)‖)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_nu j d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

theorem BandBounds.slide_joint (h : BandBounds S P Y H)
    (hT : BandBounds T P Z H) (hyz : Y ≤ Z) (hd : Disjoint S T) (j : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p L r : ℝ},
      Range (j+1) n P 2 H (2*Z) L r → Tests 4 C p 0 r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ a : ℕ, (∑ x ∈ Ico a (a+n), |∑ i ∈ range M,
        (Band.ν S j (x+i)*Band.mark T (x+i)-1)|)
        ≤ 5*n*M*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.window_joint hT hyz hd j
  refine ⟨C,hC,?_⟩
  intro M n p L r w ht hP hpM hm a
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible (d:=1) ht hP hpM hm) a

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Finset ℕ}

theorem Data.slide (h : Data A P U H N) (d : ℕ) (hd : 1 ≤ d) (c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ {M n : ℕ} {p B L r : ℝ},
      Range (Fintype.card ι) n P U H N L r → Tests (2^(d+1)) C p B r →
      exp (exp r/r) ≤ P → P ≤ M → (M:ℝ) ≤ exp L →
      ∀ (a : ℤ) (f : ℕ → ℤ → ℂ), (∀ j ∈ range n, Allowed d c M p B (f j)) →
      (∑ j ∈ range n, corr M (v A (a+j)) (f j)) ≤ 5*n*exp (-p/16) := by
  obtain ⟨C,hC,hdet⟩ := h.direct d hd c
  refine ⟨C,hC,?_⟩
  intro M n p B L r w ht hP hpM hm a f hf
  have hM : 0 < M := Nat.cast_pos.mp (zero_lt_one.trans_le (w.pmin.trans hpM))
  let _ : NeZero M := ⟨hM.ne'⟩
  exact hdet (w.feasible ht hP hpM hm) a f hf

end Chowla.MarkedArithmetic
