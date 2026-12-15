module

public import Chowla.Abelian.Leading
public import Chowla.Abelian.Phase

/-! # Removing a leading monomial

The rational part goes into the periodic multiplier. The remaining
small coefficient gives bounded variation, so a prefix retains the
correlation. All lower coefficients stay in the same coordinates.
-/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace Chowla.Abelian
open Sieve (ePhase norm_ePhase)
open Lift (Near)

variable {N k A q : ℕ} {B : ℝ} {ψ : ℕ → ℂ} {P : ℝ[X]}

lemma erase_degree (hp : P.natDegree ≤ k+1) : (P.erase (k+1)).natDegree ≤ k := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  by_cases he : i = k+1
  · simp [he]
  rw [erase_ne _ he]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma descent_cost (hB : 2 ≤ B) (A : ℕ) :
    B * (1+8*B^A) ≤ B^(A+5) := by
  have hb : 1 ≤ B := by linarith
  have hc : 16 ≤ B^4 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hB 4
    norm_num at hh
    exact hh
  calc
    _ ≤ B * (16*B^A) := mul_le_mul_of_nonneg_left (by linarith [one_le_pow₀ hb (n := A)])
      (zero_le_one.trans hb)
    _ ≤ B * (B^4*B^A) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hc (by positivity)) (zero_le_one.trans hb)
    _ = _ := by rw [pow_add]; ring

lemma descent (hB : 2 ≤ B) (hN : 0 < (N:ℝ)) (hs : Bias P ψ N B)
    (hq : 0 < q) (hqB : (q:ℝ) ≤ B^A)
    (htop : Near ((q:ℝ)*P.coeff k) (B^A/(N:ℝ)^k)) :
    ∃ m ≤ N, ∃ φ : ℕ → ℂ, (N:ℝ) ≤ B^(A+5)*m ∧
      Bias (P.erase k) φ m (B^(A+5)) := by
  have hb : 0 < B := by linarith
  have hb' : 1 ≤ B := by linarith
  have hqp : 0 < (q:ℝ) := by exact_mod_cast hq
  obtain ⟨a,ha⟩ := htop
  let γ := P.coeff k - (a:ℝ)/q
  have hγ : |γ| * (N:ℝ)^k ≤ B^A := by
    have he : (q:ℝ) * γ = (q:ℝ)*P.coeff k - a := by
      unfold γ
      field_simp
    have h₁ := (le_div_iff₀ (by positivity : 0 < (N:ℝ)^k)).mp ha
    rw [← he,abs_mul,abs_of_pos hqp,mul_assoc] at h₁
    exact (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq : (1:ℝ) ≤ q)).trans h₁
  let φ (n : ℕ) := ψ n * ePhase ((a:ℝ)/q * (n:ℝ)^k)
  have hu (n : ℕ) : ‖φ n‖ ≤ 1 := by
    unfold φ
    rw [norm_mul,norm_ePhase,mul_one]
    exact hs.unit n
  have hper : ∃ e : ℕ, 0 < e ∧ (e:ℝ) ≤ B^(A+5) ∧ Function.Periodic φ e := by
    obtain ⟨d,hd,hdB,hper⟩ := hs.period
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_succ B A).symm.trans_le (pow_le_pow_right₀ hb' (by omega)))
    · exact (periodic_multiple hper (dvd_mul_left d q)).mul
        (periodic_multiple (periodic_monomial a k hq) (dvd_mul_right q d))
  let v (n : ℕ) := ePhase (γ*(n:ℝ)^k)
  let u (n : ℕ) := φ n * ePhase ((P.erase k).eval (n:ℝ))
  have heq : phaseSum P ψ N = ∑ n ∈ range N, v n * u n := by
    refine sum_congr rfl fun n _ => ?_
    have hpoly := congrArg (fun R : ℝ[X] => R.eval (n:ℝ)) (monomial_add_erase P k)
    simp only [eval_add,eval_monomial] at hpoly
    have he : P.eval (n:ℝ) = γ*(n:ℝ)^k + (a:ℝ)/q * (n:ℝ)^k + (P.erase k).eval (n:ℝ) := by
      unfold γ
      linarith
    simp only [he,v,u,φ,phase_add]
    ring
  have hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ 8 * B^A := by
    refine (variation_monomial γ k N).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hγ (by norm_num)
  obtain ⟨m,hm,hcomp⟩ := prefix_of_variation u v N (fun _ => (norm_ePhase _).le) hV
  rw [← heq] at hcomp
  have hl : (N:ℝ) ≤ B^(A+5) * ‖phaseSum (P.erase k) φ m‖ := by
    refine hs.large.trans ((mul_le_mul_of_nonneg_left hcomp hb.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (descent_cost hB A) (norm_nonneg _)
  exact ⟨m,hm,φ,hl.trans (mul_le_mul_of_nonneg_left (phaseSum_le hu _ m) (by positivity)),
    hu,hper,(Nat.cast_le.mpr hm).trans hl⟩

lemma rescale {B M N x : ℝ} {a b i K q r d : ℕ}
    (hB : 1 ≤ B) (hM : 0 < M) (hN : 0 < N) (hMN : N ≤ B^r * M)
    (hd : (d:ℝ) ≤ B^b) (hK : b+a+r*i ≤ K)
    (he : Near ((q:ℝ)*x) (B^a/M^i)) :
    Near (((d*q:ℕ):ℝ)*x) (B^K/N^i) := by
  have hp : 0 < B := zero_lt_one.trans_le hB
  rw [Nat.cast_mul,mul_assoc]
  refine (he.nat_mul d).mono ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ B^b * B^a * (B^r*M)^i := mul_le_mul
      (mul_le_mul_of_nonneg_right hd (by positivity))
      (pow_le_pow_left₀ hN.le hMN _) (by positivity) (by positivity)
    _ = B^(b+a+r*i) * M^i := by rw [mul_pow,← pow_mul,← mul_assoc,← pow_add,← pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB hK) (by positivity)

/-- A power bound depending on the degree alone. -/
theorem inverse_weyl (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {B : ℝ} {N : ℕ} {P : ℝ[X]} {ψ : ℕ → ℂ},
      2 ≤ B → B^A ≤ N → P.natDegree ≤ k → Bias P ψ N B →
      ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ B^A ∧ ∀ i : ℕ, 0 < i → i ≤ k →
        Near ((q:ℝ)*P.coeff i) (B^A/(N:ℝ)^i) := by
  induction k with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro B N P ψ hB _ _ _
    exact ⟨1,by decide,by simp; linarith,fun _ h₁ h₂ => False.elim (by omega)⟩
  | succ k ih =>
    obtain ⟨S,hS,hw⟩ := ih
    obtain ⟨A,hA,h₁⟩ := leading k
    let r := A+5
    let K := A+r*S+r*(k+1)
    have h₁K : A+r*S ≤ K := Nat.le_add_right _ _
    have h₂K : r+r*S ≤ K := by
      have h := Nat.le_mul_of_pos_right r (by omega : 0 < k+1)
      unfold K
      omega
    refine ⟨K,by omega,?_⟩
    intro B N P ψ hB hN hp hs
    have hB' : 1 ≤ B := by linarith
    have hb : 0 < B := by linarith
    have hn : 0 < (N:ℝ) := (by positivity : 0 < B^K).trans_le hN
    obtain ⟨q,hq,hqB,hqtop⟩ := h₁ hB
      ((pow_le_pow_right₀ hB' (by omega : A ≤ K)).trans hN) hp hs
    obtain ⟨m,_,φ,hm,hs'⟩ := descent hB hn hs hq hqB hqtop
    have hB₂ : 2 ≤ B^r := hB.trans (le_self_pow₀ hB' (by unfold r;omega))
    have hms : (B^r)^S ≤ m := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < B^r)
      rw [← pow_mul,← pow_add]
      exact (pow_le_pow_right₀ hB' h₂K).trans (hN.trans hm)
    have hm' : 0 < (m:ℝ) := (by positivity : 0 < (B^r)^S).trans_le hms
    obtain ⟨d,hd,hdB,hdall⟩ := hw hB₂ hms (erase_degree hp) hs'
    rw [← pow_mul] at hdB
    refine ⟨q*d,Nat.mul_pos hq hd,?_,?_⟩
    · rw [Nat.cast_mul]
      exact (mul_le_mul hqB hdB (Nat.cast_nonneg _) (by positivity)).trans
        ((pow_add B A (r*S)).symm.trans_le (pow_le_pow_right₀ hB' h₁K))
    · intro i hi hi'
      rcases hi'.eq_or_lt with rfl | hlt
      · rw [Nat.mul_comm q d]
        exact rescale (r := 0) hB' hn hn (by simp) hdB (by omega) hqtop
      · have he := hdall i hi (by omega)
        rw [erase_ne _ hlt.ne,← pow_mul] at he
        exact rescale (r := r) hB' hm' hn hm hqB
          (Nat.add_le_add_left (Nat.mul_le_mul_left r hi') _) he

end Chowla.Abelian


