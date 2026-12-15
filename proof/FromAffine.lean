import Mathlib
import Chowla.Targets

namespace SarnakClosure

open Filter ArithmeticFunction
open scoped Topology

/-- Unit slopes, distinct shifts, first powers of Möbius, no additional forms,
and the constant periodic weight specialize the affine conclusion. -/
lemma even_correlations (h : Chowla.ShiftChowla) :
    ∀ s : Finset ℕ, s.Nonempty → Even s.card →
      Tendsto (fun N : ℕ =>
        (∑ n ∈ Finset.range N, ∏ i ∈ s, (moebius (n + i + 1) : ℝ)) / (N : ℝ))
        atTop (𝓝 0) := by
  intro s hs _
  let φ : Fin s.card ≃ s := s.equivFin.symm
  let b : Fin s.card → ℤ := fun i => (φ i).val
  have hdist (i j : Fin s.card) (hij : i ≠ j) :
      ((1 : ℕ) : ℤ) * b j ≠ ((1 : ℕ) : ℤ) * b i := by
    intro heq
    apply hij
    apply φ.injective
    apply Subtype.ext
    simp only [Nat.cast_one, one_mul, b, Int.natCast_inj] at heq
    exact heq.symm
  have ha := h.target_affine (k := s.card) (m := 0) (Finset.card_pos.mpr hs)
    (fun _ => 1) b (fun _ => Nat.one_pos) hdist
    Finset.univ (fun _ => 1) (fun _ _ => odd_one)
    (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => 2) (fun _ => even_two) (fun _ => by decide)
    (fun _ => 1) 1 Nat.one_pos (fun _ => rfl)
  have harg (n : ℕ) (i : Fin s.card) :
      (((1 : ℕ) : ℤ) * (n + 1 : ℕ) + b i).toNat = n + (φ i).val + 1 := by
    simp only [Nat.cast_one, one_mul, b]
    omega
  have hprod (n : ℕ) :
      (∏ i : Fin s.card, (moebius (n + (φ i).val + 1) : ℂ)) =
        ∏ i ∈ s, (moebius (n + i + 1) : ℂ) :=
    (Equiv.prod_comp φ (fun i : s => (moebius (n + i.val + 1) : ℂ))).trans
      (Finset.prod_coe_sort s (fun i => (moebius (n + i + 1) : ℂ)))
  apply Filter.tendsto_ofReal_iff.mp
  simpa only [Finset.mem_univ, ite_true, pow_one, harg, Fintype.prod_empty,
    one_mul, mul_one, hprod, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_sum, Complex.ofReal_prod, Complex.ofReal_intCast, Complex.ofReal_zero] using ha

end SarnakClosure
