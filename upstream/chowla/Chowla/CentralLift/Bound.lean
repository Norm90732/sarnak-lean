module

public import Chowla.CentralLift.Group

/-! # Quantitative two-step composition on polynomially growing windows

Horizontal errors have weight one and central errors weight two. Thus
composition increases only the bound and keeps the growth exponent fixed.
-/

@[expose] public section
noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

def blend (K C : ℝ) := 2*C + K*C^2

def bump (K C : ℝ) := blend K (C^3)

variable {K C M R S T : ℝ}

lemma blend_ge (hk : 0 ≤ K) (_hc : 0 ≤ C) : 2*C ≤ blend K C :=
  le_add_of_nonneg_right (by positivity)

lemma blend_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : blend K C ≤ blend K M := by
  unfold blend
  gcongr

lemma bump_ge (hk : 0 ≤ K) (hc : 1 ≤ C) : C ≤ bump K C := by
  have hc' := zero_le_one.trans hc
  have hh : C ≤ C^3 := by simpa using pow_le_pow_right₀ hc (by decide : 1 ≤ 3)
  exact hh.trans ((by linarith : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))

lemma bump_mono (hk : 0 ≤ K) (hc : 0 ≤ C) (hle : C ≤ M) : bump K C ≤ bump K M :=
  blend_mono hk (by positivity) (pow_le_pow_left₀ hc hle 3)

variable {ι : Type*}

structure Local (C R : ℝ) (e : ι → ℝ) (g : ℝ) : Prop where
  horiz : ∀ i, |e i| ≤ C*R
  central : |g| ≤ C*R^2

variable {e f : ι → ℝ} {g j : ℝ}

lemma Local.reverse (h : Local C R e g) : Local C R (-e) (-g) :=
  ⟨fun i => by simpa using h.horiz i,by simpa using h.central⟩

lemma Local.mono (h : Local C R e g) (hr : 0 ≤ R) (hle : C ≤ M) : Local M R e g :=
  ⟨fun i => (h.horiz i).trans (by gcongr),h.central.trans (by gcongr)⟩

lemma Local.resize (h : Local C S e g) (hc : 1 ≤ C)
    (hs : 0 ≤ S) (hr : 0 ≤ R) (hle : S ≤ C*R) : Local (C^3) R e g := by
  have hc' := zero_le_one.trans hc
  constructor
  · intro i
    exact (h.horiz i).trans ((mul_le_mul_of_nonneg_left hle hc').trans
      (by rw [← mul_assoc,← sq]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc (by decide : 2 ≤ 3)) hr))
  exact h.central.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hle 2) hc').trans
    (le_of_eq (by ring)))

variable [Fintype ι] {B : Bracket ι} {D : ℝ}

def cost (ι : Type*) [Fintype ι] (D : ℝ) := (Fintype.card ι:ℝ)^2 * D

lemma cost_nonneg (hD : 0 ≤ D) : 0 ≤ cost ι D := by unfold cost; positivity

lemma Local.chain (hB : B.Bounded D) (hc : 0 ≤ C) (hr : 0 ≤ R)
    (h : Local C R e g) (k : Local C R f j) :
    Local (blend (cost ι D) C) R (e+f) (g+j+B.apply e f) := by
  have hh := hB.eval (mul_nonneg hc hr) h.horiz k.horiz
  constructor
  · intro i
    rw [Pi.add_apply]
    refine (abs_add_le _ _).trans ((add_le_add (h.horiz i) (k.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (blend_ge (cost_nonneg hB.nonneg) hc) hr
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add h.central k.central)) hh).trans
  unfold blend cost
  exact le_of_eq (by ring)

structure Controlled (B : Bracket ι) (C R S : ℝ) (x y : ι → ℝ) (u v : ℝ)
    (a : Hor ι) (A : ℝ) : Prop where
  base : 1 ≤ C
  left : 1 ≤ R
  right : 1 ≤ S
  lr : S ≤ C*R
  rl : R ≤ C*S
  rep : ∃ e g, Match B x y u v a A e g ∧ Local C R e g ∧ Local C S e g

namespace Controlled
variable {x y z : ι → ℝ} {u v w A L : ℝ} {a b : Hor ι}

lemma mono (h : Controlled B C R S x y u v a A) (hle : C ≤ M) :
    Controlled B M R S x y u v a A := by
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base.trans hle,h.left,h.right,h.lr.trans (by gcongr),h.rl.trans (by gcongr),
    e,g,ha,hb.mono hr hle,hc.mono hs hle⟩

lemma reverse (h : Controlled B C R S x y u v a A) :
    Controlled B C S R y x v u (-a) (-A) := by
  obtain ⟨e,g,ha,hb,hc⟩ := h.rep
  exact ⟨h.base,h.right,h.left,h.rl,h.lr,-e,-g,ha.reverse,hc.reverse,hb.reverse⟩

lemma chain (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C S T y z v w b L) :
    Controlled B (bump (cost ι D) C) R T x z u w (a+b) (A+L+lattice B b a) := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  have hs := zero_le_one.trans h.right
  have ht := zero_le_one.trans k.right
  have hk : 0 ≤ cost ι D := cost_nonneg hB.nonneg
  have hpow : C^2 ≤ C^3 := pow_le_pow_right₀ h.base (by decide)
  have hle : C^2 ≤ bump (cost ι D) C := hpow.trans
    ((by linarith [pow_nonneg hc 3] : C^3 ≤ 2*C^3).trans (blend_ge hk (by positivity)))
  have h₁ : C ≤ C^3 := by simpa using pow_le_pow_right₀ h.base (by decide : 1 ≤ 3)
  obtain ⟨e,g,he,her,hes⟩ := h.rep
  obtain ⟨f,j,hf,hfs,hft⟩ := k.rep
  refine ⟨h.base.trans (bump_ge hk h.base),h.left,k.right,?_,?_,
    _,_,he.chain hf,Local.chain hB (by positivity) hr (her.mono hr h₁)
      (hfs.resize h.base hs hr h.lr),
    Local.chain hB (by positivity) ht (hes.resize h.base hs ht k.rl) (hft.mono ht h₁)⟩
  · apply k.lr.trans
    apply (mul_le_mul_of_nonneg_left h.lr hc).trans
    rw [← mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_right hle hr
  apply h.rl.trans
  apply (mul_le_mul_of_nonneg_left k.rl hc).trans
  rw [← mul_assoc,← sq]
  exact mul_le_mul_of_nonneg_right hle ht

lemma same (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v a L) :
    |A-L| ≤ 2*C*R^2 := by
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  rw [(he.same hf).2,mul_assoc,two_mul]
  exact (abs_sub _ _).trans (add_le_add hfr.central her.central)

lemma difference (hB : B.Bounded D) (h : Controlled B C R S x y u v a A)
    (k : Controlled B C R S x y u v b L) {Z : ℝ} (hle : R ≤ Z) :
    (∀ i, |vec (a-b) i| ≤ 2*C*Z) ∧
    |2 * B.apply x (vec (a-b)) + (A-L+lattice B a b)| ≤ blend (cost ι D) C*Z^2 := by
  have hc := zero_le_one.trans h.base
  have hr := zero_le_one.trans h.left
  obtain ⟨e,g,he,her,_⟩ := h.rep
  obtain ⟨f,j,hf,hfr,_⟩ := k.rep
  constructor
  · have hv : vec (a-b) = f-e := by
      rw [vec_sub]
      have heq := he.horiz.symm.trans hf.horiz
      calc
        _ = ((e + y + vec a) - y - e) - vec b := by abel
        _ = _ := by rw [heq]; abel
    intro i
    rw [hv,Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hfr.horiz i) (her.horiz i)).trans ?_)
    rw [← two_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [he.difference hf]
  apply (abs_add_le _ _).trans
  exact (add_le_add ((abs_sub _ _).trans (add_le_add hfr.central her.central))
    (hB.eval (mul_nonneg hc hr) her.horiz hfr.horiz)).trans
    ((le_of_eq (by unfold blend cost; ring :
      C*R^2 + C*R^2 + (Fintype.card ι:ℝ)^2 * D * (C*R)^2 =
        blend (cost ι D) C * R^2)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hle 2)
        ((by positivity : 0 ≤ 2*C).trans (blend_ge (cost_nonneg hB.nonneg) hc))))

end Controlled
end Chowla.CentralLift
