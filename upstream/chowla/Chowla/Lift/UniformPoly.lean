module

public import Chowla.Lift.Induction
public import Chowla.Lift.Margin
public import Chowla.Lift.Clear

/-! # Polynomial logarithmic lifting with uniformity over all changing data -/

@[expose] public section

namespace Chowla.Lift

open Polynomial Finset
noncomputable section
namespace Poly

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

/-- One application in terms of the cost bound M. -/
theorem eventually_top (hGRH : DirichletLNonvanishingRightOfHalf)
    (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ,
      Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y → ∀ δ : ℝ,
      ((dyadicPrimes Q).card:ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
      Top.{u} Y Q δ (A/δ^1024) k := by
  obtain ⟨A,hA,hs⟩ := scalar.{u} hGRH k hk
  refine ⟨A,hA,?_⟩
  filter_upwards [hs] with Y hy
  intro Q hq hu δ hd hd' α inst dec ne E x φ H hp he hH hc hφ
  have hh := hy Q hq hu hp he hH hd hd' hc hφ
  unfold Scalar at hh
  rwa [one_div (A/δ^1024),inv_div]

/-- A uniform induction result, including a polynomial allowance on the
input height. -/
def Uniform (k : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      ∀ δ : ℝ, ((dyadicPrimes Q).card:ℝ)^(-a) ≤ δ → δ ≤ 1 →
      Works.{u} k Y Q δ (A/δ^n)

theorem uniform_zero (hGRH : DirichletLNonvanishingRightOfHalf) : Uniform.{u} 0 := by
  obtain ⟨A,hA,hs⟩ := eventually_top.{u} hGRH 1 (by decide)
  refine ⟨A,1024,densityGap,hA,by unfold densityGap; positivity,?_⟩
  filter_upwards [hs,eventually_scale hGRH] with Y hy hc
  intro Q hq hu δ hd hd'
  have hδ := density_pos (hc _ hq hu).npos hd
  exact @work_zero.{u} Y Q δ (A/δ^1024) (@hy Q hq hu δ hd hd')
    (one_le_loss hA hδ hd' 1024)

def totalCost (k : ℕ) (A B : ℝ) (n : ℕ) :=
  2 * expense (k+1) * A^2 * (B * (2*A)^n)

def totalPower (n : ℕ) := 1024 * (2+n)

theorem total_cost_eq {A B δ : ℝ} (k n : ℕ) :
    accumulated k (A/δ^1024) (B / (1/(2*(A/δ^1024)))^n) =
      totalCost k A B n / δ^(totalPower n) := by
  unfold accumulated price totalCost totalPower
  rw [one_div, inv_pow, div_inv_eq_mul,← mul_div_assoc, div_pow, div_pow,
    pow_mul, pow_add, div_mul_eq_div_div]
  ring

theorem total_cost_ge {A B : ℝ} (k n : ℕ) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    1 ≤ totalCost k A B n := by
  have he := (by norm_num : (1:ℝ) ≤ 10).trans (expense_lb (k+1)).1
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) he) (one_le_pow₀ hA))
    (one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ (by linarith)))

theorem uniform_step (hGRH : DirichletLNonvanishingRightOfHalf)
    {k : ℕ} (ih : Uniform.{u} k) : Uniform.{u} (k+1) := by
  obtain ⟨B,n,a,hB,ha,hrec⟩ := ih
  obtain ⟨A,hA,hnext⟩ := eventually_top.{u} hGRH (k+1) (Nat.succ_pos _)
  let b := min densityGap (a/((1024:ℕ)+1:ℝ))
  have hgap := next_margin ha 1024
  refine ⟨totalCost k A B n,totalPower n,b,total_cost_ge k n hA hB,hgap.1,?_⟩
  have hA' := zero_lt_one.trans_le hA
  have hshrink := eventually_shrink hgap.2 (by positivity : (0:ℝ) < 2*A)
  filter_upwards [hrec,hnext,eventually_scale hGRH,eventually_counts hGRH hshrink]
    with Y hr ht hs hl
  intro Q hq hu δ hd hd'
  have hy := hs _ hq hu
  have hδ := density_pos hy.npos hd
  have h1 := gap_mono (by linarith [hy.n16]) (show b ≤ densityGap from min_le_left _ _) hd
  let M := A/δ^1024
  have hM : 1 ≤ M := one_le_loss hA hδ hd' _
  have hM' : 0 < 1/(2*M) := by have := zero_lt_one.trans_le hM; positivity
  have hM'' : 1/(2*M) ≤ 1 := (div_le_iff₀ (by linarith : 0 < 2*M)).mpr (by linarith)
  have h2 : ((dyadicPrimes Q).card:ℝ)^(-a) ≤ 1/(2*M) := by
    apply (hl Q hq hu δ hδ hd).trans
    unfold M
    exact le_of_eq (by field_simp)
  rw [← total_cost_eq]
  exact @work_step.{u} Y Q δ M (B / (1/(2*M))^n) k (by linarith [hy.y16])
    (@ht Q hq hu δ h1 hd') hM (one_le_loss hB hM' hM'' n) (@hr Q hq hu _ h2 hM'')

theorem uniform (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) : Uniform.{u} k := by
  induction k with
  | zero => exact uniform_zero hGRH
  | succ k ih => exact uniform_step hGRH ih

end

section

open Filter Chowla.PrimeTwist ErdosGRH
universe u

def UniformResult (k D : ℕ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (a : ℝ), 1 ≤ A ∧ 0 < a ∧
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {x : α → ℝ} {f : α → ℝ[X]} {h δ E₀ : ℝ} {b₀ : ℕ},
        Positions E x P Y Q → Balanced E → 1 ≤ E₀ → Q^5 * E₀ ≤ h →
        (P.card : ℝ)^(-a) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        0 < b₀ → (b₀:ℝ) ≤ 1/δ^D → (∀ i, (f i).natDegree ≤ k) →
        Compatible E x f k b₀ Q h E₀ →
        Result E x f P k Y h E₀ (A/δ^n)

theorem uniform_result (hGRH : DirichletLNonvanishingRightOfHalf) (k D : ℕ) :
    UniformResult.{u} k D := by
  obtain ⟨A,n,a,hA,ha,h⟩ := uniform.{u} hGRH k
  let b := min a (1/((n:ℝ)+1))
  have hA0 := zero_lt_one.trans_le hA
  have hb : 0 < b := lt_min ha (by positivity)
  have hb' : b*(n:ℝ) < 1 := by
    have h1 : b ≤ 1/((n:ℝ)+1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hcost := eventually_afford hb' hA0
  refine ⟨A,n+D,b,hA,hb,?_⟩
  filter_upwards [h,eventually_scale hGRH,eventually_counts hGRH hcost]
    with Y hY hs hQ
  intro Q hlo hup P α inst dec ne E x f h δ E₀ b₀ hp hsym hE hh hd hd' he hb₀ hb' hf hc
  have hsc := hs Q hlo hup
  have hq := hp.qpos
  have hδ := density_pos hsc.npos hd
  have hl := zero_lt_one.trans_le hE
  have hd1 := gap_mono (by linarith [hsc.n16]) (show b ≤ a from min_le_left _ _) hd
  have hm : A/δ^n ≤ Q := hQ Q hlo hup δ Q hδ hq hsc.count hd
  have ht : Q^4 * (A/δ^n * E₀) ≤ h := by
    calc
      _ ≤ Q^4 * (Q*E₀) := by gcongr
      _ = Q^5 * E₀ := by ring
      _ ≤ h := hh
  have hr := hY Q hlo hup δ hd1 hd' hp hsym he hE ht
    (clear_degree hf b₀) (clear_input hc)
  have hM := zero_lt_one.trans_le (one_le_loss hA hδ hd' n)
  apply (clear_output hb₀ hp.ypos hl hM hr).mono hp.ypos hl (by positivity)
  exact (mul_le_mul_of_nonneg_left hb' hM.le).trans (le_of_eq (by
    rw [div_mul_div_comm,mul_one,pow_add]))

end

end Poly
end
end Chowla.Lift
