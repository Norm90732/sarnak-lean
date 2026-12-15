module

public import Chowla.Paper.RealCutoffs

/-! # Equivalence of the ordinary and mixed affine conclusions

The reverse direction of the equivalence restricts the real cutoff to the
integers, sets all slopes to one and removes all the extra factors.
-/

@[expose] public section
set_option autoImplicit false
open Filter Finset ArithmeticFunction
open scoped Topology Asymptotics

namespace Chowla
namespace Paper

/-- The complete mixed affine assertion, with the real cutoff of the paper. -/
def Main : Prop :=
  ∀ {k m : ℕ}, 0 < k → ∀ (a : Fin k → ℕ) (b : Fin k → ℤ), (∀ i, 0 < a i) →
    (∀ i j, i ≠ j → (a i : ℤ) * b j ≠ (a j : ℤ) * b i) →
    ∀ (s : Finset (Fin k)) (r : Fin k → ℕ), (∀ i ∈ s, Odd (r i)) →
    ∀ (a' : Fin m → ℕ) (b' : Fin m → ℤ), (∀ j, 0 < a' j) →
    ∀ (e : Fin m → ℕ), (∀ j, Even (e j)) → (∀ j, 0 < e j) →
    ∀ (c : ℤ → ℂ) (d : ℤ), 0 < d → Function.Periodic c d →
    (fun x : ℝ =>
      ∑ n ∈ Icc 1 ⌊x⌋₊, c n *
        (∏ i, if i ∈ s then
          (moebius (((a i : ℤ) * n + b i).toNat) : ℂ) ^ r i
        else (liouville (((a i : ℤ) * n + b i).toNat) : ℂ)) *
        ∏ j, (moebius (((a' j : ℤ) * n + b' j).toNat) : ℂ) ^ e j) =o[atTop]
      (fun x : ℝ => (x:ℂ))

theorem Main.shiftChowla (h : Main) : ShiftChowla := by
  intro s hs
  let b (i : Fin s.card) : ℕ := (s.equivFin.symm i).val
  have hb : Function.Injective b := fun _ _ he =>
    s.equivFin.symm.injective (Subtype.ext he)
  have hdet (i j : Fin s.card) (hne : i ≠ j) :
      ((1:ℕ):ℤ) * (b j : ℤ) ≠ ((1:ℕ):ℤ) * (b i : ℤ) := by
    simpa using show b j ≠ b i from fun he => hne (hb he.symm)
  have hprod (n : ℕ) : (∏ i, L (n + b i)) = ∏ j ∈ s, L (n + j) := by
    refine prod_bij (fun i _ => b i) (fun i _ => (s.equivFin.symm i).2)
      (fun _ _ _ _ he => hb he) ?_ (fun _ _ => rfl)
    intro j hj
    exact ⟨s.equivFin ⟨j, hj⟩, mem_univ _, by simp [b]⟩
  have ho := h (m:=0) (card_pos.mpr hs) (fun _ => 1) (fun i => (b i:ℤ))
    (fun _ => Nat.one_pos) hdet ∅ (fun _ => 1) (fun _ _ => odd_one)
    (fun _ => 1) (fun _ => 0) (fun _ => Nat.one_pos)
    (fun _ => 2) (fun _ => even_two) (fun _ => by decide)
    (fun _ => 1) 1 one_pos (fun _ => rfl)
  have ht := ho.tendsto_div_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hc : Tendsto (fun N : ℕ => (mean N (fun n => ∏ j ∈ s, L (n+j)) : ℂ))
      atTop (𝓝 0) := by
    refine ht.congr' (Eventually.of_forall ?_)
    intro N
    have hnat (m n : ℕ) : ((m:ℤ)+1+n).toNat = m+1+n := by omega
    simp only [Function.comp_apply,Nat.floor_natCast,sum_starts,mean,← hprod]
    simp [L,hnat]
  simpa only [Function.comp_def,Complex.ofReal_re,Complex.zero_re] using
    (Complex.continuous_re.tendsto _).comp hc

end Paper

theorem shiftChowla_iff_paperMain : ShiftChowla ↔ Paper.Main :=
  ⟨fun h _ _ => h.real_affine,Paper.Main.shiftChowla⟩

end Chowla
