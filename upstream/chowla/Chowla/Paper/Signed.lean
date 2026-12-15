module

public import Chowla.Consequences
import Mathlib.Tactic.Ring

/-! # Centered sign patterns at integer shifts

A common translation moves all shifts into the naturals. Expansion over
the nonempty subsets then uses ordinary Chowla with a fixed periodic test.
The argument retains the whole starting interval, including its finite
prefix where a nonpositive argument makes the prescribed pattern fail.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset ArithmeticFunction
open scoped Topology

namespace Chowla

private theorem signs (s : Finset ℤ) (f ε : ℤ → ℤ)
    (hf : ∀ i ∈ s, f i = 1 ∨ f i = -1) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    (if ∀ i ∈ s, f i = ε i then (2:ℝ)^s.card else 0) =
      ∏ i ∈ s, (1 + (ε i:ℝ) * (f i:ℝ)) := by
  split_ifs with h
  · rw [← prod_const]
    refine prod_congr rfl ?_
    intro i hi
    rw [h i hi]
    rcases hε i hi with he|he <;> simp [he,one_add_one_eq_two]
  · push Not at h
    obtain ⟨i,hi,hne⟩ := h
    symm
    apply prod_eq_zero hi
    rcases hf i hi with he|he <;> rcases hε i hi with ht|ht <;> simp_all

/-- After centering at the uniform sign probability, the discrepancy against
each fixed periodic weight tends to zero. All shifts can be signed. -/
theorem ShiftChowla.signed_pattern (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (c : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (hc : Function.Periodic c d) :
    Tendsto (fun N => mean N (fun n => c n *
      ((if ∀ i ∈ s, liouville ((n:ℤ)+i).toNat = ε i then (2:ℝ)^s.card else 0) - 1)))
      atTop (𝓝 0) := by
  let T := ∑ i ∈ s, i.natAbs
  let u (i : ℤ) := ((T:ℤ)+i).toNat
  have hu (i : ℤ) (hi : i ∈ s) : (u i:ℤ) = (T:ℤ)+i := by
    have hle : i.natAbs ≤ T := single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hi
    exact Int.toNat_of_nonneg (by omega)
  have hij : Set.InjOn u (s : Set ℤ) := by
    intro i hi j hj he
    have h' := congrArg (fun n : ℕ => (n:ℤ)) he
    rw [hu i hi,hu j hj] at h'
    exact add_left_cancel h'
  have hc' : Function.Periodic (fun n => c (n+T)) d := by
    intro n
    change c (n+d+T) = c (n+T)
    rw [Nat.add_right_comm n d T]
    exact hc _
  let pieces := s.powerset.erase ∅
  have hpart (t : Finset ℤ) (ht : t ∈ pieces) :
      Tendsto (fun N => mean N (fun n => c (n+T) *
        ∏ i ∈ t, ((ε i:ℝ) * L (n+u i)))) atTop (𝓝 0) := by
    obtain ⟨hne,ht⟩ := mem_erase.mp ht
    have hinj := hij.mono (show (t : Set ℤ) ⊆ s from mem_powerset.mp ht)
    have hm := h.periodic (t.image u) ((nonempty_iff_ne_empty.mpr hne).image u) _ _ hd hc'
    have hm' := hm.const_mul (∏ i ∈ t, (ε i:ℝ))
    rw [mul_zero] at hm'
    refine hm'.congr' (Eventually.of_forall ?_)
    intro N
    simp only [mean,prod_image hinj,prod_mul_distrib,← mul_div_assoc,mul_sum]
    exact congrArg (· / (N:ℝ)) (sum_congr rfl fun i _ => by ring)
  have hlim := tendsto_finsetSum pieces hpart
  rw [sum_const_zero] at hlim
  apply Affine.mean_zero_of_translate T
  refine hlim.congr' (Eventually.of_forall ?_)
  intro N
  unfold mean
  rw [← sum_div,sum_comm]
  refine congrArg (· / (N:ℝ)) (sum_congr rfl ?_)
  intro j _
  let f (i : ℤ) := liouville (((j+1+T:ℕ):ℤ)+i).toNat
  have hf (i : ℤ) (hi : i ∈ s) : f i = liouville (j+1+u i) := by
    unfold f
    rw [Nat.cast_add,add_assoc,← hu i hi,← Nat.cast_add,Int.toNat_natCast]
  have hsg : ∀ i ∈ s, f i = 1 ∨ f i = -1 := by
    intro i hi
    rw [hf i hi,liouville_apply (by omega)]
    exact neg_one_pow_eq_or ℤ _
  have he := signs s f ε hsg hε
  have hprod : (∏ i ∈ s, (1 + (ε i:ℝ) * (f i:ℝ))) =
      ∏ i ∈ s, (1 + (ε i:ℝ) * L (j+1+u i)) :=
    prod_congr rfl fun i hi => by rw [hf i hi,L]
  rw [hprod,prod_one_add,← sum_erase_add _ _ (show ∅ ∈ s.powerset by simp),prod_empty] at he
  rw [← mul_sum]
  exact congrArg (fun x => c (j+1+T)*x) (eq_sub_iff_add_eq.mpr he.symm)

end Chowla
