module

public import Chowla.Archimedean.Blocks
public import Chowla.Archimedean.Scales
public import Chowla.Terminal.Limits

/-! # Application of the periodic Mellin estimate -/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Terminal
open Ladder Levels.Band PrimeTwist MarkedArithmetic

variable {a b B C : ℝ} {D : Scene} {j k : ℕ}

theorem outer_band (D : Scene) : D.U = dyadicPrimes D.Q := by
  ext p
  rw [Scene.U,Law.mem_primes,mem_dyadicPrimes]
  exact ⟨fun ⟨⟨hl,hu⟩,hp⟩ => ⟨by exact_mod_cast hl,by exact_mod_cast hu,hp⟩,
    fun ⟨hl,hu,hp⟩ => ⟨⟨by exact_mod_cast hl,by exact_mod_cast hu⟩,hp⟩⟩

theorem dyadic_bounds {P Q : ℕ} {H : ℝ} {S : Finset ℕ}
    (hp : 2 ≤ P) (hpq : (P:ℝ) ≤ Q) (hh : 1 ≤ H)
    (hs : S ⊆ Law.primes Q) (hm : 1/H ≤ mass S) :
    BandBounds S P Q H := by
  refine ⟨fun _ hv => (Law.mem_primes.mp (hs hv)).2,?_,hm,
    by exact_mod_cast (show 1 ≤ P by omega),hpq,hh⟩
  intro p hv
  obtain ⟨hl,hu⟩ := (Law.mem_primes.mp (hs hv)).1
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem tagged_eq (D : Scene) :
    Mellin.tagged D.S (dyadicPrimes D.Q) D.j =
    fun n => (F D.S (mark D.U) D.j n : ℂ) := by
  ext1 n
  rw [← outer_band, Mellin.tagged, F, mul_right_comm]

theorem terminal_archimedean (hw : D.Window a b B C)
    (h : ArchSpace D.x D.j k a B C) (hb : 100 ≤ b)
    (ht : Mellin.Target ℕ D.X k) :
    D.Archimedean k := by
  have hpg := ArchSpace.posP hw
  have hgap := h.gap hw hb
  have hpq : (D.P:ℝ) ≤ D.Q := by linarith
  have hH : 1 ≤ (R D.x)^5 := one_le_pow₀ hw.scale
  have h₁ := dyadic_bounds hw.posP le_rfl hH hw.primes hw.massP
  have h₂ : BandBounds (dyadicPrimes D.Q) D.P D.Q ((R D.x)^5) := by
    rw [← outer_band]
    exact dyadic_bounds hw.posP hpq hH (Finset.Subset.refl _) hw.massQ
  have hd : Disjoint D.S (dyadicPrimes D.Q) := by
    apply disjoint_left.mpr
    intro p hp hq
    have hl := (Law.mem_primes.mp (hw.primes hp)).1.2
    have hu := (mem_dyadicPrimes.mp hq).1
    exact (show (p:ℝ) < 2*D.P by exact_mod_cast hl).not_ge (hgap.trans hu)
  intro V hv t ht' l r q ψ hl hq hψ hf
  have hht := h.small hw
  have ht'' : |t| ≤ (D.X:ℝ)^(k:ℝ) := by rwa [Real.rpow_natCast]
  have hm := hv.volume_mul hht (by exact_mod_cast hw.posQ)
    ((h.period_lt hw).le.trans hpq) (by exact_mod_cast hw.length)
  have hi := ht h₁ h₂ hpq hd (h.q_lower hw hb) (h.q_upper hw)
    (h.p_upper hw) (h.coeff.trans h.save) (rate_ge_one h.scale k)
    (h.period_lt hw) h.period_le ht'' (hv.windows hht hl) hm q ψ hq hψ hf
  rw [tagged_eq D] at hi
  exact hi.trans h.budget

/-- Uniform in the two dyadic prime ranges and lengths at each fixed
depth and rate exponent. -/
theorem archimedean_of_target (ha : 0 < a) (hb : 100 ≤ b)
    (ht : ∀ᶠ X : ℝ in atTop, Mellin.Target ℕ X k) :
    ∀ᶠ D in scenes a b B C j, D.Archimedean k := by
  have hc : Tendsto (fun D => (D.X:ℝ)) (scenes a b B C j) atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_ceil _) large_x
  filter_upwards [window,large_x.eventually (arch_space ha B C j k),
    hc.eventually ht] with D hw h hu
  exact terminal_archimedean hw.1 (hw.2.symm ▸ h) hb (@hu)

end Chowla.Terminal
