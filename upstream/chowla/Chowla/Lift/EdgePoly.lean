module

public import Chowla.Lift.PolyStatement
public import Chowla.Lift.Centers
public import Chowla.Lift.Interpolate

/-! # Edge bounds for leading coefficients and local logarithms -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

variable {α : Type*} {E : Edges α} {x : α → ℝ} {f g : α → ℝ[X]}
  {P : Finset ℕ} {k b p q i : ℕ} {a l : α} {m t y h Y Q L K T : ℝ}

theorem edge_degree (hf : ∀ r, (f r).natDegree ≤ k) (a l : α) (p q : ℕ) :
    (edge f a l p q).natDegree ≤ k :=
  (natDegree_sub_le _ _).trans (max_le ((dilation_degree _ _).trans (hf a))
    ((dilation_degree _ _).trans (hf l)))

theorem edge_eval (f : α → ℝ[X]) (a l : α) (p q : ℕ) (t : ℝ) :
    (edge f a l p q).eval t = (f a).eval (q*t) - (f l).eval (p*t) := by
  simp [edge]

theorem top_phase (hk : 0 < k) (hf : ∀ r, (f r).natDegree ≤ k)
    (hc : Compatible E x f k 1 Q h L) :
    Phase E (fun r => (f r).coeff k) k (L * (Q/h)^k) := by
  intro a l p q he
  obtain ⟨m,_,hm⟩ := hc he
  have h1 := hm k hk le_rfl
  rw [Nat.cast_one,one_mul,Chowla.PrimeTwist.Spectrum.shift_top (edge_degree hf _ _ _ _),
    edge,coeff_sub,comp_C_mul_X_coeff,comp_C_mul_X_coeff,
    mul_comm _ ((q:ℝ)^k),mul_comm _ ((p:ℝ)^k)] at h1
  exact h1

theorem dilated_logs (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h) (ht : |q*t-h*x a| ≤ 6*h) :
    Real.log (q*t/(h*x a)) - Real.log (p*t/(h*x l)) =
      Real.log (q*x l/(p*x a)) := by
  have ha := hp.xpos a
  have hl := hp.xpos l
  have hq := hp.qpos.trans_le (hp.band _ (hp.labels he).2).1
  have hr := hp.qpos.trans_le (hp.band _ (hp.labels he).1).1
  have ht' : 0 < t := by
    have h1 : 12 ≤ x a := hy.trans (hp.scale a).1
    have h2 := (abs_le.mp ht).1
    have h3 : 0 < q*t := by nlinarith
    exact pos_of_mul_pos_right h3 hq.le
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- If each correction agrees locally with a common multiple of log, its edge
has tiny positive coefficients about any allowed integral center. -/
theorem error_edge (hp : Positions E x P Y Q) (he : (p,q) ∈ E a l)
    (hy : 12 ≤ Y) (hh : 0 < h)
    (hg : ∀ r, (g r).natDegree ≤ k)
    (ha : ∀ t : ℝ, |t-h*x a| ≤ 6*h → |(g a).eval t - T * Real.log (t/(h*x a))| ≤ K)
    (hl : ∀ t : ℝ, |t-h*x l| ≤ 6*h → |(g l).eval t - T * Real.log (t/(h*x l))| ≤ K)
    (hm : |m-h*x a/q| ≤ h/Q) (hi : 0 < i) (hik : i ≤ k) :
    |(taylor m (edge g a l p q)).coeff i| ≤ (interpolation k * (2*K)) * (Q/h)^i := by
  let c := T * Real.log (q*x l/(p*x a))
  let r := edge g a l p q - C c
  have hd : r.natDegree ≤ k :=
    (natDegree_sub_le _ _).trans (max_le (edge_degree hg _ _ _ _) (by simp))
  have hr (t : ℝ) (ht : |t-m| ≤ h/Q) : |r.eval t| ≤ 2*K := by
    obtain ⟨h1,h2⟩ := two_centers hp he hh hm ht
    have hc : c = T*Real.log (q*t/(h*x a)) - T*Real.log (p*t/(h*x l)) := by
      rw [← mul_sub,dilated_logs hp he hy hh h1]
    rw [show r = _ from rfl,eval_sub,eval_C,edge_eval,hc,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add (ha _ h1) (hl _ h2)).trans_eq (two_mul _).symm)
  have hQ := hp.qpos
  have hval := translated_bound hd (div_pos hh hQ) hr hik
  unfold r at hval
  rw [map_sub,taylor_C,coeff_sub,coeff_C,ite_eq_right hi.ne',sub_zero] at hval
  rw [show (Q/h)^i = ((h/Q)^i)⁻¹ by rw [← inv_pow,inv_div], ← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity)).mpr hval

end Poly
end
end Chowla.Lift
