module

public import Chowla.Lift.Precision
public import Chowla.Lift.Output

/-! # Fixed-parameter induction from scalar comparisons to polynomial comparisons -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

variable {α : Type*} [DecidableEq α] {S : Finset α} {E : Edges α}
  {f g : α → ℝ[X]} {x : α → ℝ} {a : α → ℤ} {k b b' : ℕ}
  {Y Q h L T M T' M' : ℝ}

def join (k b' : ℕ) (a : ℤ) (R : ℤ[X]) := R + C (b':ℤ) * mono (k+1) a

theorem join_degree {R : ℤ[X]} (hR : R.natDegree ≤ k) (b' : ℕ) (z : ℤ) :
    (join k b' z R).natDegree ≤ k+1 :=
  (natDegree_add_le _ _).trans (max_le (hR.trans (Nat.le_succ k))
    ((natDegree_C_mul_le _ _).trans (mono_degree _ _)))

theorem join_eval (k b' : ℕ) (z : ℤ) (R : ℤ[X]) (t : ℝ) :
    (integerPart (join k b' z R)).eval t = (integerPart R).eval t + b' * (z * t^(k+1)) := by
  simp [integerPart,join,mono]

def accumulated (k : ℕ) (M M' : ℝ) := 2 * price (k+1) M * M'

theorem pair_bound {v w B : ℝ} (hb : 0 < b) (hm : 1 ≤ M') (hB : 0 ≤ B)
    (hv : |v| ≤ M' * B) (hw : |w| ≤ B) :
    |v / b + w| ≤ 2 * B * M' := by
  have hb1 : (1:ℝ) ≤ b := by exact_mod_cast hb
  have h1 : |v / b| ≤ |v| := by
    have hnn : |(b:ℝ)| = (b:ℝ) := abs_of_nonneg (Nat.cast_nonneg b)
    rw [abs_div,hnn]
    exact div_le_self (abs_nonneg _) hb1
  exact (abs_add_le _ _).trans ((add_le_add (h1.trans hv)
    (hw.trans (le_mul_of_one_le_left hB hm))).trans (le_of_eq (by ring)))

theorem Descends.reconstruct (hs : Descends S E x f g a k b Y Q h L M T)
    (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M') (hb' : 0 < b')
    {u : α} (hu : u ∈ S)
    (hr : Approx (reduced S (k+1) b f g a u) k b' (h*x u) h T' (M' * (price (k+1) M * L))) :
    Approx (f u) (k+1) (b*b') (h*x u) h (T'/b + T) (accumulated k M M' * L) := by
  obtain ⟨c,R,hdeg,herr⟩ := hr
  have hb := hs.bpos
  have hcost := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  refine ⟨c/b,join k b' (a u) R,join_degree hdeg _ _,?_⟩
  intro t ht
  have h1 := herr t ht
  rw [reduced_eval hu] at h1
  have h2 := hs.correction u hu t (by linarith)
  have h3 := pair_bound hb hm' (mul_pos hcost hl).le h1 h2
  rw [join_eval,Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq (by unfold accumulated; ring)))
  congr 1
  field_simp
  ring

theorem accumulated_ge (k : ℕ) (hm : 1 ≤ M) (hm' : 1 ≤ M') :
    M' ≤ accumulated k M M' := by
  have h := hm.trans (price_le (k+1) hm)
  exact le_mul_of_one_le_left (zero_le_one.trans hm') (by linarith)

theorem Descends.combine (hs : Descends S E x f g a k b Y Q h L M T)
    (hy : 1 ≤ Y) (hh : 0 < h) (hl : 0 < L) (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (P : Finset ℕ) (hr : Result (induced E S) x (reduced S (k+1) b f g a) P
      k Y h (price (k+1) M * L) M') :
    Result E x f P (k+1) Y h L (accumulated k M M') := by
  obtain ⟨V,b',T',hv,hb',hb'',ht',hf⟩ := hr
  rw [count_induced] at hv
  have hp := zero_lt_one.trans_le (hm.trans (price_le (k+1) hm))
  have hY := zero_lt_one.trans_le hy
  have hM := zero_lt_one.trans_le hm'
  refine ⟨V ∩ S,b*b',T'/b+T,?_,Nat.mul_pos hs.bpos hb',?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hM (accumulated_ge k hm hm')).trans hv
  · rw [Nat.cast_mul]
    apply mul_le_mul _ hb'' (Nat.cast_nonneg _) (by positivity)
    linarith [hs.ble,price_le (k+1) hm]
  · have h1 : |T'| ≤ M' * (price (k+1) M * L * Y^((k+1)+1)) := by
      rw [← mul_assoc M']
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (Nat.le_succ _))
        (by positivity))
    exact (pair_bound hs.bpos hm' (by positivity) h1 hs.size).trans
      (le_of_eq (by unfold accumulated; ring))
  intro u hu
  obtain ⟨hu',hu⟩ := mem_inter.mp hu
  exact hs.reconstruct hh hl hm hm' hb' hu (hf u hu')

end

open Chowla.PrimeTwist
universe u

variable {Y Q δ M M' : ℝ} {k : ℕ}

/-- The extra factor M in the lower bound on h pays for all future scale changes.
A single spare power of Q will absorb it uniformly. -/
def Works (k : ℕ) (Y Q δ M : ℝ) : Prop :=
  let P := dyadicPrimes Q
  ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] {E : Edges α}
    {x : α → ℝ} {f : α → ℝ[X]} {h L : ℝ}, Positions E x P Y Q → Balanced E →
    δ * (Fintype.card α:ℝ) * (P.card:ℝ)^2 ≤ countEdges E univ univ →
    1 ≤ L → Q^4 * (M * L) ≤ h → (∀ r, (f r).natDegree ≤ k) → Compatible E x f k 1 Q h L →
    Result E x f P k Y h L M

theorem work_zero (ht : Top.{u} Y Q δ M 1) (hm : 1 ≤ M) : Works.{u} 0 Y Q δ M := by
  intro α inst dec ne E x f h L hp hsym hc hL _ hf _
  have hq := hp.qpos
  have hphi : Phase E (fun _ => 0) 1 (1/(10*Q^(3*1))) := by
    intro a l p q _
    apply Near.of_abs
    simp only [mul_zero,sub_zero,abs_zero]
    positivity
  obtain ⟨S,_,_,_,_,_,hedge,_,_⟩ := ht hp hsym le_rfl hc hphi
  have hY := hp.ypos
  have hM := zero_lt_one.trans_le hm
  have hl := zero_lt_one.trans_le hL
  refine ⟨S,1,0,le_trans (le_of_eq (by ring)) hedge,by decide,by simpa using hm,?_,?_⟩
  · rw [abs_zero]; positivity
  intro r _
  refine ⟨(f r).coeff 0,0,by simp,?_⟩
  intro t _
  have he : (f r).eval t = (f r).coeff 0 := by
    conv_lhs => rw [eq_C_of_natDegree_le_zero (hf r),eval_C]
  simp [integerPart,he,mul_nonneg hM.le hl.le]

theorem work_step (hy : 12 ≤ Y) (ht : Top.{u} Y Q δ M (k+1))
    (hm : 1 ≤ M) (hm' : 1 ≤ M')
    (ih : Works.{u} k Y Q (1/(2*M)) M') :
    Works.{u} (k+1) Y Q δ (accumulated k M M') := by
  intro α inst dec ne E x f h L hp hsym he hL hh hf hc
  have hY := hp.ypos
  have hQ := hp.qpos
  have hl := zero_lt_one.trans_le hL
  have hM := zero_lt_one.trans_le hm
  have hprice := hm.trans (price_le (k+1) hm)
  have hprice0 := zero_lt_one.trans_le hprice
  have hp' : price (k+1) M * M' ≤ accumulated k M M' := by
    unfold accumulated
    exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans hm')
  have hn : 10 ≤ accumulated k M M' := by
    have hn' := (le_mul_of_one_le_right hprice0.le hm').trans hp'
    linarith [price_ge (k+1) hm]
  have hh' : Q^4 * (10*L) ≤ h := by
    apply le_trans _ hh
    gcongr
  obtain ⟨S,b,g,a,T,hs,hd⟩ := ht.step hp hsym hy hL hh' hm he hf hc
  have hsize : (Fintype.card α:ℝ) ≤ 2*Y := by simpa using hp.card_bound univ
  have hnext := next_density hsize hM hs
  have hscale : Q^4 * (M' * (price (k+1) M * L)) ≤ h := by
    apply le_trans _ hh
    rw [← mul_assoc M',mul_comm M']
    gcongr
  have hout := ih (hp.sub (induced_le E S)) (hsym.induced S) hnext
    (one_le_mul_of_one_le_of_one_le hprice hL) hscale hd.degree hd.comparison
  exact hd.combine hp.hY (lt_of_lt_of_le (by positivity) hh') hl hm hm' (dyadicPrimes Q) hout

end Poly
end
end Chowla.Lift
