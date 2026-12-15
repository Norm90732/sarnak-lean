module

public import Chowla.Transport.Native
public import Chowla.Transport.Room

/-! # Finite transport at the scales of the lift comparison -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 Filter

namespace Chowla.Transport

lemma controlled_weaken {L ι : Type*} [LieRing L] [LieAlgebra ℚ L]
    {s P T T' X Y Z : ℕ} {N : ℝ} {F : NilpotentLieFiltration L s}
    {G : Subgroup (Orbit F.realification)} {e : Basis ι ℚ L}
    (h : Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Y) (Quality F e N Y) P T 1 Y)
    (ht : T' ≤ T) (hy : Y ≤ Z) :
    Controlled (progression F.realification) G (Quality F e N X)
      (Quality F e (P*N) Z) (Quality F e N Z) P T' 1 Z := by
  intro g
  obtain ⟨E,hE,he,S,hS,hs,hrow⟩ := h g
  refine ⟨E,hE,(Nat.mul_le_mul_right _ ht).trans he,S,hS.trans hy,?_,?_⟩
  · intro z hz
    exact ⟨(hs z hz).1.mono hy, (hs z hz).2⟩
  · intro p hp he b a r har hg
    obtain ⟨z,hz,hl,hr,hres⟩ := hrow p hp he b a r har hg
    exact ⟨z,hz,hl,hr,hres.mono hy⟩

theorem native_factor_finite {s : ℕ} (hs : 1 ≤ s) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → ∀ P H₀ H : ℕ, H₀ ≤ H →
      (H₀:ℝ)^(1/20:ℝ) ≤ Real.log P → Real.exp ((u+C)^C) ≤ H₀ →
      ∀ T : ℕ, (T:ℝ) ≤ Real.exp u →
      ∀ {L : Type*} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
      (D : RationalFilteredNilmanifold L s d) (A : Target D.filtration),
      D.GeometryComplexityLE u →
      ∀ X : ℕ, (X:ℝ) ≤ Real.exp u →
      (∀ j, Spanned D.basis ⌈Real.exp ((u+2)^4)⌉₊ (A.space j)) →
      Controlled (progression D.filtration.realification) A.real.group
        (Quality D.filtration D.basis H X)
        (Quality D.filtration D.basis ((P:ℝ)*H) (cap C u))
        (Quality D.filtration D.basis H (cap C u)) P T 1 (cap C u) := by
  obtain ⟨B,w,_,_,h⟩ := native_factor_uniform hs
  obtain ⟨R,hR⟩ := eventually_atTop.mp h
  obtain ⟨C,hC,hroom⟩ := finite_room s w R B
  refine ⟨C,hC,?_⟩
  intro u hu P H₀ H hH hl he T hT L _ _ d D A hD X hX hA
  obtain ⟨hy,hp,hn,hsmall⟩ := hroom u hu P H₀ H hH hl he
  have ht : T ≤ repeatCount R u :=
    (Nat.cast_le.mp (hT.trans (Nat.le_ceil _))).trans (Nat.le_add_left _ _)
  exact controlled_weaken (hR (repeatCount R u) (Nat.le_add_right _ _) u hu D A hD X hX hA
    P H hp hn hsmall) ht hy

end Chowla.Transport
