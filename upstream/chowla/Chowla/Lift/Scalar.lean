module

public import Chowla.Lift.Polynomial
public import Chowla.Lift.Iterate

/-! # The scalar synchronization theorem for prescribed labelled edges -/

@[expose] public section

namespace Chowla.Lift

open Filter Finset ErdosGRH Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum
noncomputable section

/-- A simultaneously synchronized subset with polynomial dependence on δ.
Each vertex has its own numerator. The denominator and the real coefficient
are common to the entire set, and the count is in the original graph. -/
def Scalar (Y Q H δ A : ℝ) (k : ℕ) {α : Type*} [Fintype α]
    (E : Edges α) (X φ : α → ℝ) : Prop :=
  Synchronized E univ X φ (dyadicPrimes Q) k Y Q (1/(10*H))
    (A/δ^1024) (A/δ^1024) (δ^1024/A)

universe u

/-- Quantitative scalar frequency synchronization. The dyadic label set consists
of all primes Q ≤ p < 2Q, and the edge set may use any subset of the labels.
The hypothesis on Dirichlet L-functions enters only through the estimates for
those prime labels. -/
theorem scalar (hGRH : DirichletLNonvanishingRightOfHalf) (k : ℕ) (hk : 0 < k) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
      let P := dyadicPrimes Q
      ∀ {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
        {E : Edges α} {X φ : α → ℝ} {H δ : ℝ},
        Positions E X P Y Q → Balanced E → Q^(3*k) ≤ H →
        (P.card : ℝ)^(-densityGap) ≤ δ → δ ≤ 1 →
        δ * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ →
        Phase E φ k (1/(10*H)) → Scalar Y Q H δ A k E X φ := by
  obtain ⟨A,hA,hpoly⟩ := polynomial.{u} hk
  refine ⟨A,hA,?_⟩
  have hg : densityGap * 512 < 1/40000 := by unfold densityGap; norm_num
  filter_upwards [eventually_scale hGRH,
    Paths.eventually_ready.{u} hGRH cut_pos hg,
    Real.tendsto_log_atTop.eventually (eventually_sized.{u} hk),
    eventually_counts hGRH eventually_params, eventually_counts hGRH eventually_degree,
    eventually_terminal.{u} hGRH hk] with Y hscale hprep hsized hparams hdeg ht
  intro Q hQ hu P α inst dec ne E X φ H δ hp hsym hH hd hd' he hφ
  have hs := hscale Q hQ hu
  have hδ := (Real.rpow_pos_of_pos hs.npos _).trans_le hd
  have hH' := (one_le_pow₀ hp.hQ).trans hH
  have hH0 := zero_lt_one.trans_le hH'
  have hδ8 : 0 < δ/8 := by positivity
  have hD : (P.card : ℝ)^(-densityGap) ≤ 8*(δ/8) := by linarith
  have hcount : 8 * (δ/8) * (Fintype.card α : ℝ) * (P.card : ℝ)^2 ≤ countEdges E univ univ := by
    rw [show 8*(δ/8) = δ by ring]
    exact he
  obtain ⟨hP,hn,hprep'⟩ := hprep Q hQ hu
  obtain ⟨U,W,V,hinit⟩ := hprep' hp hsym hδ8 (by linarith) (J := 0) le_rfl
    (by linarith) hD hcount
  have hpar := hparams Q hQ hu δ hδ hd' hd
  have hseed : Sized (frame hp k hH0 φ) (cutoff δ) (strong δ) := by
    unfold LiftParams Round at hpar
    exact hsized (frame hp k hH0 φ) rfl hs.log_q hs.log_n hH (cutoff δ) (strong δ)
      hpar.start hpar.strong hpar.fraction
  obtain ⟨G,hle,hpr,U',W',V',hr⟩ := iterate hk hδ hd' hp hsym hH0 hφ hP hn hseed hpar hinit
  have hs' := descend hδ hd' hp hH' hpar (hdeg Q hQ hu δ hδ hd' hd) (ht Q hQ hu) G hle hpr hr
  exact hpoly hp.ypos hp.qpos (by positivity) hδ hd' hs'

end
end Chowla.Lift
