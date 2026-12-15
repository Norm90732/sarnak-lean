module

public import Chowla.Lift.Kernel

/-! # Local coordinates on the two ends of a labelled edge -/

@[expose] public section

namespace Chowla.Lift

namespace Poly

variable {α : Type*} {E : Edges α} {X : α → ℝ} {P : Finset ℕ}
  {Y Q h m t : ℝ} {x y : α} {p q : ℕ}

theorem align (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h) :
    |h*X x/q - h*X y/p| ≤ h/Q := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hp0 := hQ.trans_le (hp.band _ h1).1
  have hq0 := hQ.trans_le (hp.band _ h2).1
  have hs : h*X x/q - h*X y/p = h / (p*q:ℝ) * (p * X x - q * X y) := by
    field_simp
  rw [hs,abs_mul,abs_of_pos (by positivity : 0 < h/(p*q:ℝ))]
  have hl : |p * X x - q * X y| ≤ Q := (hp.loc he).trans (by linarith)
  have hmul := mul_le_mul (hp.band _ h1).1 (hp.band _ h2).1 hQ.le hp0.le
  exact (mul_le_mul (div_le_div_of_nonneg_left hh.le (by positivity) hmul) hl
    (abs_nonneg _) (by positivity)).trans (le_of_eq (by field_simp))

theorem two_centers (hp : Positions E X P Y Q) (he : (p,q) ∈ E x y) (hh : 0 < h)
    (hm : |m - h*X x/q| ≤ h/Q) (ht : |t-m| ≤ h/Q) :
    |q*t - h*X x| ≤ 6*h ∧ |p*t - h*X y| ≤ 6*h := by
  obtain ⟨h1,h2⟩ := hp.labels he
  have hQ := hp.qpos
  have hdiv := div_pos hh hQ
  have hl := (abs_sub_le t m (h*X x/q)).trans (add_le_add ht hm)
  have hr := (abs_sub_le t (h*X x/q) (h*X y/p)).trans (add_le_add hl (align hp he hh))
  have aux (r : ℕ) (hr : r ∈ P) (u : ℝ) (hle : |t-h*u/r| ≤ 3*(h/Q)) :
      |r*t-h*u| ≤ 6*h := by
    have h0 := hQ.trans_le (hp.band _ hr).1
    rw [← mul_div_cancel₀ (h*u) h0.ne', ← mul_sub,abs_mul,abs_of_pos h0]
    exact (mul_le_mul (hp.band _ hr).2 hle (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp; ring))
  exact ⟨aux q h2 _ (by linarith),aux p h1 _ (by linarith)⟩

end Poly
end Chowla.Lift
