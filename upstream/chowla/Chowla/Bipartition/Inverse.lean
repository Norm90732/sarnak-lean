module

public import Chowla.Lift.Raw

/-! # Reversing comparisons in the two-step quotient -/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace Chowla.Lift.Poly
open PrimeTwist.Spectrum

variable {ι : Type*}

theorem eval_neg_integer (d : ℕ) (D : ℕ → ℤ) (t : ℝ) :
    rightEval d (-D) t = -rightEval d D t := by
  simp only [rightEval,coeffEval,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]

theorem eval_neg_vector (d b : ℕ) (c : ℕ → ι → ℤ) (t : ℝ) :
    rightVector d b (-c) t = -rightVector d b c t := by
  funext i
  exact (congrArg (· / (b:ℝ)) (eval_neg_integer d (fun j => c j i) t)).trans
    (neg_div ..)

variable [Fintype ι]

theorem reverse_central (B : Bracket ι)
    {x y u c : ι → ℝ} {z w D g : ℝ} (h : x = u+y+c)
    (hz : z-w = D + g + B.apply u y + B.apply (u+y) c) :
    w-z = -D + -g + B.apply (-u) x + B.apply (-u+x) (-c) := by
  have hn (a b : ι → ℝ) : B.apply (-a) b = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,neg_mul,sum_neg_distrib]
  have hn' (a b : ι → ℝ) : B.apply a (-b) = -B.apply a b := by
    simp only [Bracket.apply,Pi.neg_apply,mul_neg,sum_neg_distrib]
  rw [h]
  simp only [Bracket.add_right,Bracket.add_left,hn,hn',Bracket.self] at hz ⊢
  linarith

variable {B : Bracket ι} {d b p q : ℕ} {vx vy : ℕ → ι → ℝ} {zx zy : ℕ → ℝ}
    {c : ℕ → ι → ℤ} {D : ℕ → ℤ} {K K' m m' r : ℝ}

def reverseCost (d : ℕ) (K : ℝ) := windowCost d * K * (((d : ℝ) + 1) * 2) ^ d

def RawEdge.weaken (e : RawEdge B d b vx vy zx zy p q c D K m r) (hu : K ≤ K') :
    RawEdge B d b vx vy zx zy p q c D K' m r :=
  ⟨e.e,e.g,e.edeg,e.gdeg,fun t ht i => (e.esmall t ht i).trans hu,
    fun t ht => (e.gsmall t ht).trans hu,e.horizontal,e.central⟩

def RawEdge.inverse (e : RawEdge B d b vx vy zx zy p q c D K m r)
    (hK : 0 ≤ K) (hr : 0 < r) (hmm : |m'-m| ≤ r) (hu : reverseCost d K ≤ K') :
    RawEdge B d b vy vx zy zx q p (-c) (-D) K' m' r := by
  have hs (t : ℝ) (ht : |t-m'| ≤ r) : |t-m| ≤ 2*r :=
    (abs_sub_le t m' m).trans (by linarith)
  refine ⟨fun i => -e.e i,-e.g,fun i => ?_,?_,?_,?_,?_,?_⟩
  · simpa using e.edeg i
  · simpa using e.gdeg
  · intro t ht i
    rw [eval_neg,abs_neg]
    exact (window_extension (e.edeg i) hK hr (fun s hh => e.esmall s hh i)
      (hs t ht) (by norm_num)).trans hu
  · intro t ht
    rw [eval_neg,abs_neg]
    exact (window_extension e.gdeg hK hr e.gsmall (hs t ht) (by norm_num)).trans hu
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_vector,he,e.horizontal]
    abel
  · intro t
    have he : (fun i => (-e.e i).eval t) = -(fun i => (e.e i).eval t) := by
      funext i
      simp only [eval_neg,Pi.neg_apply]
    rw [eval_neg_integer,neg_div,eval_neg,eval_neg_vector,he]
    exact reverse_central B (e.horizontal t) (e.central t)

end Chowla.Lift.Poly
