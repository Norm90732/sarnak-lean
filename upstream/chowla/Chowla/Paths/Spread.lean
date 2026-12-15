module

public import Chowla.Paths.Unreached

/-! # Propagating the strong and weak walks

The first weak step uses the comparison from the original graph. The next
five use only the degree conditions and the unit column sum bound.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] [DecidableEq α] {w C ε t d σ β e : ℝ}
  {T Ts Tw : α → α → ℝ} {U W S : Finset α} {V : ℕ → Finset α}

theorem Design.side_le_one (h : Design w T U W V t d σ β) : t ≤ 1 := by
  have hp : 0 < mass w U := (h.dpos.trans_le h.small).trans_le h.left
  have hu : U.Nonempty := by
    by_contra! hh
    simp [hh,mass] at hp
  obtain ⟨x,hx⟩ := hu
  exact (h.toRight x hx).trans (h.bounds.deg_le _ _)

theorem missing_first (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hw : Bounds w Tw)
    (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hu : mass w (missing Ts Tw S 0 U) < σ) :
    e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t) := by
  let A := missing Ts Tw S 0 U
  let B := missing Ts Tw S 1 W
  have ht := h.dpos.trans_le h.small
  have ha : C * mass w A ≤ t / 2 :=
    (mul_le_mul_of_nonneg_left hu.le hc.nonneg).trans hsig
  have h₁ : t * mass w B ≤ e + edges w T B A :=
    missing_edges h.bounds hw hle hloss h.toLeft Ts S 0
  have h₂ := hc.rect h.bounds B A
  have h₃ : mass w B + mass w A ≤ 4 := by
    linarith [(mass_mono h.bounds.hw (subset_univ B)).trans hm,
      (mass_mono h.bounds.hw (subset_univ A)).trans hm]
  have h₄ := mul_le_mul_of_nonneg_right ha (mass_nonneg h.bounds.hw B)
  have h₅ := mul_le_mul_of_nonneg_left h₃ hc.eps
  have h₆ : t * mass w B ≤ 6 * e := by linarith
  rw [← mul_div_assoc, le_div_iff₀ ht]
  change (e + mass w B) * t ≤ _
  have he' := hc.eps.trans he
  linarith [mul_le_of_le_one_right he' h.side_le_one]

theorem missing_layers (h : Design w T U W V t d σ β)
    (hw : Bounds w Tw) (hle : ∀ x y, Tw x y ≤ T x y)
    (hloss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : 0 ≤ e) (hW : e + mass w (missing Ts Tw S 1 W) ≤ 4 * e * (2 / t))
    (i : ℕ) (hi : i ≤ 4) :
    e + mass w (missing Ts Tw S (2+i) (V i)) ≤
      4 * e * (2 / t) ^ 2 * (2 / d) ^ i := by
  have ht := h.dpos.trans_le h.small
  induction i with
  | zero =>
    have h₀ : ∀ x ∈ V 0 \ W, t ≤ deg w T x W := by
      intro x hx
      rw [h.start] at hx
      obtain ⟨hmem,hn⟩ := mem_sdiff.mp hx
      exact h.toRight x ((mem_union.mp hmem).resolve_right hn)
    have h₁ := missing_step h.bounds hw hle hloss he ht h.side_le_one h₀ Ts S 1
    refine h₁.trans ?_
    rw [pow_zero,mul_one,sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hW (by positivity)
  | succ i ih =>
    have h₁ := missing_step h.bounds hw hle hloss he h.dpos
      (h.small.trans h.side_le_one) (h.new i hi) Ts S (2+i)
    refine h₁.trans ?_
    rw [pow_succ (2/d), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (Nat.le_of_succ_le hi))
      (div_nonneg (by norm_num) h.dpos.le)

/-- Quantitative exceptional mass with separate dependence on both the
bipartite degree threshold t and the new-layer threshold d. -/
theorem Design.spread_sharp (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 4 * e * (2 / t) ^ 2 * (2 / d) ^ 4 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  have hu := missing_strong h.bounds hs h₁ h.paths hsLoss hS hSm Tw
  have hW := missing_first h hc hm hw h₂ hwLoss he hsig hu
  have he' := hc.eps.trans he
  have hL := missing_layers h hw h₂ hwLoss he' hW 4 le_rfl
  refine ⟨missing Ts Tw S 6 (V 4), missing_subset _ _ _ _ _,
    (le_add_of_nonneg_left he').trans hL, ?_⟩
  intro x hx
  obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
  exact Classical.byContradiction fun hne => hn (mem_missing.mpr ⟨hx',hne⟩)

/-- Four strong steps and six weak steps suffice at every surviving layer. -/
theorem Design.spread (h : Design w T U W V t d σ β) (hc : Majorant w C ε T)
    (hm : mass w (univ : Finset α) ≤ 2) (hs : Bounds w Ts) (hw : Bounds w Tw)
    (h₁ : ∀ x y, Ts x y ≤ T x y) (h₂ : ∀ x y, Tw x y ≤ T x y)
    (hsLoss : edges w T univ univ - edges w Ts univ univ < β / 4)
    (hwLoss : edges w T univ univ - edges w Tw univ univ ≤ e)
    (he : ε ≤ e) (hsig : C * σ ≤ t / 2) (hS : S ⊆ U) (hSm : σ ≤ mass w S) :
    ∃ R ⊆ V 4, mass w R ≤ 10 * e * (2 / d) ^ 6 ∧
      ∀ x ∈ V 4 \ R, ∃ y, Reaches Ts S 4 y ∧ Reaches Tw {y} 6 x := by
  obtain ⟨R,hR,hmR,hr⟩ := h.spread_sharp hc hm hs hw h₁ h₂ hsLoss hwLoss he hsig hS hSm
  have he' := hc.eps.trans he
  have hd := h.dpos
  have ht := hd.trans_le h.small
  refine ⟨R,hR,hmR.trans ?_,hr⟩
  rw [show (6 : ℕ) = 2 + 4 from rfl, pow_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul (by linarith)
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by norm_num) hd h.small) _)
    (sq_nonneg _) (by positivity)

end Chowla.Paths
