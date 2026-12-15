module

public import Chowla.Lift.Density

/-! # One common polynomial loss for all three conclusions -/

@[expose] public section

namespace Chowla.Lift

noncomputable section

variable {k : ℕ} {δ K Y Q H t : ℝ}

theorem density_retained (hk : 0 < k) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      0 < degree δ ∧ δ^1024 ≤ K * retained k (degree δ) := by
  obtain ⟨c,hc,h⟩ := degree_lower
  have hr := residueCost_pos hk
  refine ⟨(2*residueCost k)^2 / c^4,by positivity,?_⟩
  intro δ hδ hu
  have hd := h δ hδ hu
  refine ⟨(by positivity : 0 < c*δ^256).trans_le hd,?_⟩
  rw [retained_eq, div_mul_div_comm, mul_comm (c^4),mul_div_mul_left _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [show δ^1024 * c^4 = (c * δ^256)^4 by
    rw [mul_pow,← pow_mul, mul_comm]]
  exact pow_le_pow_left₀ (by positivity) hd 4

def polynomialCost (k : ℕ) (K : ℝ) :=
  (2 * cost k)^5 * (1 + (1 + 2*locationCost*K) * 4^k)

theorem density_costs (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hK : 0 < K) (ht : 0 < t) (ht' : t ≤ 1)
    (h : δ^1024 ≤ K * retained k t) :
    maxDen k t ≤ K/δ^1024 ∧ errorBound k t ≤ polynomialCost k K / δ^1024 := by
  have hb := maxDen_pos hk ht
  have hμ := retained_pos hk ht
  have h1 : δ^1024 ≤ 1 := pow_le_one₀ hδ.le hδ'
  have h2 : δ^1024 / retained k t ≤ K := (div_le_iff₀ hμ).mpr h
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ maxDen k t * (K * retained k t) := mul_le_mul_of_nonneg_left h hb.le
      _ = K * t^2 := by unfold retained; field_simp
      _ ≤ K := mul_le_of_le_one_right hK.le (pow_le_one₀ ht.le ht')
  have hl := locationCost_pos
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2*locationCost)
  rw [le_div_iff₀ (by positivity)]
  unfold errorBound errorCost polynomialCost gain
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold cost; positivity)
  have h4 : (1 + 2 * locationCost / retained k t) * δ^1024 ≤ 1 + 2*locationCost*K := by
    rw [add_mul,one_mul,div_mul_eq_mul_div,mul_div_assoc]
    exact add_le_add h1 h3
  rw [add_mul,one_mul,mul_right_comm _ ((4:ℝ)^k)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable {α : Type*} {E : Edges α} {V : Finset α} {X φ : α → ℝ} {P : Finset ℕ}
  {B C μ B' C' μ' : ℝ}

theorem Synchronized.weaken
    (h : Synchronized E V X φ P k Y Q H B C μ)
    (hy : 0 ≤ Y) (hq : 0 ≤ Q) (hH : 0 ≤ H)
    (hb : B ≤ B') (hc : C ≤ C') (hμ : μ' ≤ μ) :
    Synchronized E V X φ P k Y Q H B' C' μ' := by
  obtain ⟨S,b,z,hb0,hb1,hs,he,hz,hp⟩ := h
  refine ⟨S,b,z,hb0,hb1.trans hb,hs,le_trans ?_ he,hz.trans ?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hμ hy) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
      (by positivity)
  intro x hx
  obtain ⟨a,ha⟩ := hp x hx
  exact ⟨a,ha.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩

/-- Uniform power 1024. Its multiplicative constant is independent of Y, Q,
the phases and the graph. -/
theorem polynomial (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {α : Type*} {E : Edges α} {V : Finset α}
      {X φ : α → ℝ} {P : Finset ℕ} {Y Q H δ : ℝ},
      0 < Y → 0 < Q → 0 < H → 0 < δ → δ ≤ 1 →
      Synchronized E V X φ P k Y Q H (maxDen k (degree δ))
        (errorBound k (degree δ)) (retained k (degree δ)) →
      Synchronized E V X φ P k Y Q H (A / δ^1024) (A / δ^1024) (δ^1024 / A) := by
  obtain ⟨K,hK,h⟩ := density_retained hk
  let A := max 1 (max K (polynomialCost k K))
  have ha : 1 ≤ A := le_max_left _ _
  have hka : K ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hca : polynomialCost k K ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨A,ha,?_⟩
  intro α E V X φ P Y Q H δ hy hq hh hd hd' hsync
  obtain ⟨ht,hμ⟩ := h δ hd hd'
  obtain ⟨hb,hc⟩ := density_costs hk hd hd' hK ht (degree_le_one hd hd') hμ
  exact hsync.weaken hy.le hq.le hh.le
    (hb.trans (div_le_div_of_nonneg_right hka (by positivity)))
    (hc.trans (div_le_div_of_nonneg_right hca (by positivity)))
    ((div_le_iff₀ (zero_lt_one.trans_le ha)).mpr (hμ.trans (by
      rw [mul_comm _ A]
      exact mul_le_mul_of_nonneg_right hka (retained_pos hk ht).le)))

end
end Chowla.Lift
