module

public import Chowla.CentralLift.Descent
public import Chowla.PrimeTwist.PolynomialEdge

/-! # From a comparison on one physical window to the initial relation -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- A uniform radius for the input comparisons. -/
def startCost (d : ℕ) (K : ℝ) :=
  max ((3:ℝ)^(d+1)) (windowCost d * K * (((d:ℝ)+1)*3)^d)

lemma startCost_ge (d : ℕ) (K : ℝ) : 1 ≤ startCost d K :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _)

lemma relative_location {p q X Y t Q : ℝ} (hQ : 0 < Q) (hp : Q ≤ p) (hq : q ≤ 2*Q)
    (hq' : 0 ≤ q) (h : |p*X-q*Y| ≤ Q/10) :
    1 + |q*t-X| ≤ 3 * (1+|p*t-Y|) := by
  have hp' := hQ.trans_le hp
  have hq'' : q/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have he : q*t-X = (q/p)*(p*t-Y) - (p*X-q*Y)/p := by field_simp; ring
  rw [he]
  have h₁ : |q/p * (p*t-Y)| ≤ 2 * |p*t-Y| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hq' hp'.le)]
    exact mul_le_mul_of_nonneg_right hq'' (abs_nonneg _)
  have h₂ : |(p*X-q*Y)/p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  linarith [abs_sub (q/p * (p*t-Y)) ((p*X-q*Y)/p),abs_nonneg (p*t-Y)]

lemma window_radius {h t x Q : ℝ} {q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) :
    |t - h*x/q| ≤ (1+|q*t/h-x|)*(h/Q) := by
  have hp := hQ.trans_le hq
  rw [show t-h*x/q = (q*t/h-x)*(h/q) by field_simp,abs_mul,abs_of_pos (by positivity : 0 < h/q)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (div_le_div_of_nonneg_left hh.le hQ hq) (by positivity) (by positivity)

lemma start_bound {d : ℕ} {A K : ℝ} (_hk : 0 ≤ K) (ha : 1 ≤ A) :
    windowCost d * K * (((d:ℝ)+1)*(3*A))^d ≤ startCost d K * A^(d+1) := by
  rw [← mul_assoc ((d:ℝ)+1),mul_pow,← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha (Nat.le_succ _))
    (pow_nonneg (zero_le_one.trans ha) _) (zero_le_one.trans (startCost_ge d K))

omit [Fintype ι] in
lemma as_local {K T R : ℝ} {e : ι → ℝ} {g : ℝ} (hk : 0 ≤ K)
    (hr : 1 ≤ R) (hle : T ≤ R)
    (he : ∀ i, |e i| ≤ K*T) (hg : |g| ≤ K*T) : Local K R e g := by
  have hR : R ≤ R^2 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2 by decide)
  exact ⟨fun i => (he i).trans (mul_le_mul_of_nonneg_left hle hk),
    hg.trans (mul_le_mul_of_nonneg_left (hle.trans hR) hk)⟩

namespace Charts
variable {G : Charts α ι} {x y : α} {p q : ℕ} {K : ℝ} {A : Coeff} {c : Hor ι}

abbrev Original (G : Charts α ι) (x y : α) (p q : ℕ) (K : ℝ) (c : Hor ι) (A : Coeff) :=
  PolynomialEdge G.B G.d (G.v x) (G.v y) (G.z x) (G.z y) p q c A K
    (G.h * G.X x / q) (G.h / G.Q)

def Input (G : Charts α ι) (K : ℝ) (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, Nonempty (G.Original x y p q K c A)

lemma compare_input (hK : 0 ≤ K) (hp : p ∈ G.P) (hq : q ∈ G.P)
    (hloc : |p*G.X x - q*G.X y| ≤ G.Q/10) (h : G.Original x y p q K c A) :
    G.Comp (startCost G.d K) (x,p) (y,q) c (truncate G.d A) := by
  have h0 := G.hpos
  have hQ := G.pos.Qpos
  have hC := startCost_ge G.d K
  have hC' := zero_le_one.trans hC
  have hp' := G.pos.band _ hp
  have hq' := G.pos.band _ hq
  refine ⟨hloc.trans ?_,degree_truncate _ _,0,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left hQ.le hC)
    linarith
  intro t
  let a := 1+|q*t/G.h-G.X x|
  let b := 1+|p*t/G.h-G.X y|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hab : a ≤ 3*b := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hp'.1 hq'.2 (Nat.cast_nonneg _) hloc
  have hba : b ≤ 3*a := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hq'.1 hp'.2 (Nat.cast_nonneg _)
        ((abs_sub_comm _ _).le.trans hloc)
  let r := min a b
  have hr : 1 ≤ r := le_min ha hb
  have har : a ≤ 3*r := by
    rcases le_total a b with hl | hl
    · rw [show r = a from min_eq_left hl]
      linarith
    rwa [show r = b from min_eq_right hl]
  have ht := (window_radius (x := G.X x) (t := t) h0 hQ hq'.1).trans
    (mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ G.h/G.Q))
  obtain ⟨e,g,he,hg,hx,hy⟩ := PolynomialEdge.enlarge h hK (by positivity) ht (by linarith) (start_bound hK hr)
  rw [eval_truncate,Int.cast_zero,add_zero]
  refine ⟨hC,G.weight_ge _ _,G.weight_ge _ _,?_,?_,e,g,⟨hx,hy⟩,?_,?_⟩
  · have hi := pow_le_pow_left₀ (zero_le_one.trans hb) hba G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans ha) _))
  · have hi := pow_le_pow_left₀ (zero_le_one.trans ha) hab G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hb) _))
  · exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
      (min_le_left _ _) G.n) he hg
  exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
    (min_le_right _ _) G.n) he hg

end Charts
end Chowla.CentralLift

/-! # Marked path uniqueness from horizontal exclusion -/

namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι} {C L : ℝ}
  {x y : α} {a b p q : ℕ} {c f : Hor ι} {A B : Coeff}

lemma Compare.anchor (h : G.Compare C x y a b c A) (ha : 0 < a) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x t) (G.weight y (b*(t/a)))
      (vectorEval G.d (G.v x) t) (vectorEval G.d (G.v y) (b*(t/a)))
      (coeffEval G.d (G.z x) t) (coeffEval G.d (G.z y) (b*(t/a)))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)] using hk (t/a)

lemma Compare.discrepancy (ha : 0 < a)
    (h : G.Compare (G.ceiling L) x y a b c A)
    (k : G.Compare (G.ceiling L) x y a b f B) :
    (∀ i, |(form G.B (c-f) i:ℝ)| ≤ G.height L) ∧
    ∃ j : ℤ, ∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x (form G.B (c-f)) t +
        ((rightEval G.d A (t/a) + j) - rightEval G.d B (t/a))| ≤ G.accuracy L := by
  obtain ⟨m,hm⟩ := h.anchor ha
  obtain ⟨n,hn⟩ := k.anchor ha
  constructor
  · have hw : G.weight x (G.h*G.X x) ≤ 2^G.n := by
      rw [G.weight_center]
      exact one_le_pow₀ (by norm_num)
    exact form_bound G.hB ((hm _).difference G.hB (hn _) hw).1
  refine ⟨m-n+lattice G.B c f,?_⟩
  intro t ht
  have hw : G.weight x t ≤ 2^G.n := by
    simpa using G.weight_small (x := x) (q := 1) (t := t) one_pos (by simpa)
  have hh := ((hm t).difference G.hB (hn t) hw).2
  rw [test,linear_form,Int.cast_add,Int.cast_sub,accuracy,K]
  convert hh using 2
  ring

def Clean (G : Charts α ι) (L : ℝ) (bad : α → Finset ℕ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height L) →
    ∀ p ∈ G.P, ∀ q ∈ G.P, p ∉ bad x → q ∉ bad x →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x u t - rightEval G.d D (t/(p*q:ℕ))| ≤ G.accuracy L

lemma Clean.unique {bad : α → Finset ℕ} (hc : G.Clean L bad) (hl : G.Long L)
    (hp : p ∈ G.P) (hq : q ∈ G.P) (hxp : p ∉ bad x) (hxq : q ∉ bad x)
    (h : G.Compare (G.ceiling L) x y (p*q) b c A)
    (k : G.Compare (G.ceiling L) x y (p*q) b f B) :
    ∀ i : ℕ, 0 < i → i ≤ G.d → A i = B i := by
  have ha : 0 < p*q := Nat.mul_pos (G.pos.prime _ hp).pos (G.pos.prime _ hq).pos
  obtain ⟨hform,j,hj⟩ := Compare.discrepancy ha h k
  have hf : form G.B (c-f) = 0 := by
    by_contra hne
    apply hc x _ hne hform p hp q hq hxp hxq (plusConst (B-A) (-j))
    intro t ht
    rw [plusConst_eval,sub_eq_add_neg B A,eval_add,eval_neg,Int.cast_neg]
    convert hj t ht using 2
    ring
  intro i hi hid
  have he (t : ℝ) (ht : |t-G.h*G.X x| ≤ G.h) :
      |(rightEval G.d A (t/(p*q:ℕ))+j) - (rightEval G.d B (t/(p*q:ℕ))+(0:ℤ))| ≤
        G.accuracy L := by
    simpa only [hf,test,linear_zero,zero_add,Int.cast_zero,add_zero] using hj t ht
  have heq := compare_scaled ha ha he (G.long_pair hl hp hq) i hi hid
  exact mul_right_cancel₀ (show ((p*q:ℕ):ℤ)^i ≠ 0 by positivity) heq

def levels (G : Charts α ι) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => G.jump (levels G L n)

lemma levels_mono (G : Charts α ι) (L : ℝ) : Monotone (G.levels L) :=
  monotone_nat_of_le_succ fun _ => G.jump_large _

def Path (G : Charts α ι) (L : ℝ) (n : ℕ) (x y : α) (a b : ℕ) (A : Coeff) : Prop :=
  1 ≤ n ∧ ∃ c, G.Compare (G.levels L n) x y a b c A

def separation {bad : α → Finset ℕ} (hC : 1/10 ≤ C) (hw : G.Wide L)
    (hc : G.Clean L bad) (hl : G.Long L) :
    Separation (G.geometry C L hC hw) where
  bad := bad
  Path := G.Path L
  one := by
    intro x y p q r c A hp hq hr h
    change G.Comp L (x,p) (y,q) c A at h
    exact ⟨le_rfl,c,(h.2.2.dilate r).mono (G.jump_large L)⟩
  append := by
    rintro n x y z a b d A B hn ⟨h₁,c,hc⟩ ⟨_,f,hf⟩
    exact ⟨Nat.succ_pos _,c+f,hc.chain (hf.mono (G.levels_mono L h₁))⟩
  unique := by
    rintro n x y p q b A B hn hp hq hxp hxq ⟨_,c,hc'⟩ ⟨_,f,hf⟩
    exact hc.unique hl hp hq hxp hxq
      (hc'.mono (G.levels_mono L (by decide : 1 ≤ 3))) (hf.mono (G.levels_mono L hn))

end Chowla.CentralLift.Charts
