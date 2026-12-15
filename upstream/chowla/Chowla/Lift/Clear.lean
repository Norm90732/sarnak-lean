module

public import Chowla.Lift.Output

/-! # Clearing a common denominator before degree descent -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f : α → ℝ[X]} {E : Edges α} {x : α → ℝ}
  {Y Q h L M T δ : ℝ} {P : Finset ℕ} {k b b₀ : ℕ}

def clear (b : ℕ) (f : α → ℝ[X]) := fun a => C (b:ℝ) * f a

theorem clear_degree (hf : ∀ r, (f r).natDegree ≤ k) (b : ℕ) :
    ∀ r, (clear b f r).natDegree ≤ k :=
  fun r => (natDegree_C_mul_le _ _).trans (hf r)

theorem clear_input (hc : Compatible E x f k b₀ Q h L) :
    Compatible E x (clear b₀ f) k 1 Q h L := by
  intro a l p q he
  obtain ⟨m,hm,hcoeff⟩ := hc he
  refine ⟨m,hm,?_⟩
  intro i hi hik
  have h : edge (clear b₀ f) a l p q = C (b₀:ℝ) * edge f a l p q := by
    rw [edge,edge,clear,clear,C_mul_comp,C_mul_comp,mul_sub]
  rw [h,taylor_mul,taylor_C,coeff_C_mul,Nat.cast_one,one_mul]
  exact hcoeff i hi hik

theorem clear_output (hb : 0 < b₀) (hy : 0 < Y) (hl : 0 < L) (hm : 0 < M)
    (hr : Result E x (clear b₀ f) P k Y h L M) :
    Result E x f P k Y h L (M*b₀) := by
  obtain ⟨S,b,T,hedge,hb',hle,ht,hf⟩ := hr
  have hnn : |(b₀:ℝ)| = (b₀:ℝ) := abs_of_nonneg (Nat.cast_nonneg b₀)
  have hb1 : (1:ℝ) ≤ b₀ := by exact_mod_cast hb
  have hle' := le_mul_of_one_le_right hm.le hb1
  refine ⟨S,b*b₀,T/b₀,(div_le_div_of_nonneg_left (by positivity) hm hle').trans hedge,
    Nat.mul_pos hb' hb,?_,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)
  · rw [abs_div,hnn]
    exact ((div_le_self (abs_nonneg _) hb1).trans ht).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle' hl.le) (by positivity))
  intro a ha
  obtain ⟨c,R,hR,herr⟩ := hf a ha
  refine ⟨c/b₀,R,hR,?_⟩
  intro t ht'
  specialize herr t ht'
  rw [clear,eval_mul,eval_C] at herr
  rw [Nat.cast_mul,show (f a).eval t -
      (c/b₀+(integerPart R).eval t/((b:ℝ)*b₀)+T/b₀*Real.log (t/(h*x a))) =
      (b₀*(f a).eval t-(c+(integerPart R).eval t/b+T*Real.log (t/(h*x a))))/b₀ by
        field_simp,abs_div,hnn]
  exact ((div_le_self (abs_nonneg _) hb1).trans herr).trans
    (mul_le_mul_of_nonneg_right hle' hl.le)

end Poly
end
end Chowla.Lift
