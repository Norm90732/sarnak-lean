module

public import Chowla.Lift.EdgePoly

/-! # Exact removal of a rational leading term -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {f g : α → ℝ[X]} {a : α → ℤ} {k b p q i : ℕ}
  {u v : α} {m : ℤ} {S : Finset α}

def mono (k : ℕ) (z : ℤ) : ℤ[X] := C z * X^k

theorem mono_degree (k : ℕ) (z : ℤ) : (mono k z).natDegree ≤ k :=
  (natDegree_C_mul_le _ _).trans (by simp)

@[simp] theorem integer_mono (k : ℕ) (z : ℤ) :
    integerPart (mono k z) = C (z:ℝ) * X^k := by
  simp [integerPart,mono]

@[simp] theorem eval_mono (k : ℕ) (z : ℤ) (t : ℝ) :
    (integerPart (mono k z)).eval t = (z:ℝ) * t^k := by simp

theorem integer_comp (R : ℤ[X]) (q : ℕ) :
    integerPart (R.comp (C (q:ℤ)*X)) = (integerPart R).comp (C (q:ℝ) * X) := by
  simp [integerPart,map_comp]

theorem integer_taylor (R : ℤ[X]) (m : ℤ) (i : ℕ) :
    (taylor (m:ℝ) (integerPart R)).coeff i = ((taylor m R).coeff i : ℝ) := by
  have h := coeff_map (p := taylor m R) (Int.castRingHom ℝ) i
  simpa [integerPart,map_taylor] using h

theorem integral_edge (R : α → ℤ[X]) (u v : α) (p q : ℕ) (m : ℤ) (i : ℕ) :
    Near ((taylor (m:ℝ) (edge (fun x => integerPart (R x)) u v p q)).coeff i) 0 := by
  rw [edge,← integer_comp,← integer_comp,map_sub,coeff_sub,integer_taylor,integer_taylor]
  exact Near.of_eq ((taylor m ((R u).comp (C (q:ℤ) * X))).coeff i -
    (taylor m ((R v).comp (C (p:ℤ) * X))).coeff i) (by push_cast; rfl)

/-- Lower-degree polynomial after clearing the common denominator. -/
def reduced [DecidableEq α] (S : Finset α) (k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) (u : α) :=
  if u ∈ S then C (b:ℝ) * (f u - g u) - integerPart (mono k (a u)) else 0

variable [DecidableEq α]

theorem reduced_degree (hf : ∀ u, (f u).natDegree ≤ k+1)
    (hg : ∀ u, (g u).natDegree ≤ k+1)
    (ht : ∀ u ∈ S, (b:ℝ)*((f u).coeff (k+1) - (g u).coeff (k+1)) = a u) (u : α) :
    (reduced S (k+1) b f g a u).natDegree ≤ k := by
  unfold reduced
  split
  · rename_i hu
    rw [integer_mono]
    have hdeg := (natDegree_sub_le _ _).trans (max_le
      ((natDegree_C_mul_le (b:ℝ) _).trans ((natDegree_sub_le _ _).trans
        (max_le (hf u) (hg u))))
      ((natDegree_C_mul_le (a u:ℝ) (X^(k+1))).trans (by simp)))
    exact natDegree_le_pred hdeg (by simp [coeff_sub,ht u hu])
  · simp

theorem reduced_edge (hu : u ∈ S) (hv : v ∈ S) (p q k b : ℕ)
    (f g : α → ℝ[X]) (a : α → ℤ) :
    edge (reduced S k b f g a) u v p q =
      C (b:ℝ) * (edge f u v p q - edge g u v p q) -
        edge (fun r => integerPart (mono k (a r))) u v p q := by
  simp only [edge,reduced,ite_eq_left hu,ite_eq_left hv,sub_comp,C_mul_comp]
  ring

theorem reduced_near {L M : ℝ} (hu : u ∈ S) (hv : v ∈ S) (k b : ℕ) (a : α → ℤ)
    (hf : Near ((taylor (m:ℝ) (edge f u v p q)).coeff i) L)
    (hg : |(taylor (m:ℝ) (edge g u v p q)).coeff i| ≤ M) :
    Near ((taylor (m:ℝ) (edge (reduced S k b f g a) u v p q)).coeff i) (b*(L+M)) := by
  have hr := integral_edge (fun r => mono k (a r)) u v p q m i
  have h := ((hf.sub (Near.of_abs hg)).nat_mul b).sub hr
  rw [reduced_edge hu hv, map_sub,taylor_mul,taylor_C,map_sub,coeff_sub,coeff_C_mul,coeff_sub]
  rwa [add_zero] at h

theorem reduced_eval (hu : u ∈ S) (k b : ℕ) (f g : α → ℝ[X]) (a : α → ℤ) (t : ℝ) :
    (reduced S k b f g a u).eval t =
      b * ((f u).eval t - (g u).eval t) - (a u:ℝ) * t^k := by
  simp [reduced,hu]

end Poly
end
end Chowla.Lift
