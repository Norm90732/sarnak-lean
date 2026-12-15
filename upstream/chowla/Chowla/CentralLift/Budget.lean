module

public import Chowla.CentralLift.Concrete
public import Chowla.CentralLift.Terminal
public import Chowla.Forbidden.Single

/-! # One quantitative budget for the concrete lifting geometry -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts
variable {α ι : Type*} [Fintype ι] (G : Charts α ι)

/-- The maximal radius used in eleven moves, followed by covering and
regularity. The recursion has fixed length, independent of the number of lifts. -/
def moves (K : ℝ) : ℕ → ℝ
  | 0 => G.grow (startCost G.d K)
  | i+1 => G.grow (G.grow (G.grow (G.grow (moves K i))))

def last (K : ℝ) := G.grow (G.grow (G.moves K 11))
def limit (K : ℝ) := G.grow (G.last K)
def colors (K : ℝ) := paletteSize ι (G.radius (startCost G.d K))
def colorCap (K : ℝ) := paletteSize ι (G.radius (G.limit K))

def load (K : ℝ) : ℕ :=
  let L := G.limit K
  let R := G.last K
  let J := G.colorCap K
  let pack := 4 * (J * Chowla.Clusters.width L) * Chowla.Clusters.width (2 * R)
  let move := J * Chowla.Clusters.width (6*R) * ((Chowla.Clusters.width R)^2 + (Chowla.Clusters.width R)^4)
  max (Chowla.Clusters.width L) (max J (max pack (max (2*move) (4*paletteSize ι (G.height L)))))

/-- Original-coordinate exclusion, before any exceptional labels are chosen. -/
def Excludes (K : ℝ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height (G.limit K)) →
    ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
      |G.test x u t - rightEval G.d D t| ≤ G.accuracy (G.limit K)

lemma long_wide {L : ℝ} (h : G.Long L) : G.Wide L := by
  have hq : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hq' := zero_lt_one.trans_le hq
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have he : 2*G.radius L * (2^G.n)^2 ≤ 2*G.accuracy L := by
    have hle : 2*G.radius L ≤ blend G.K (G.ceiling L) :=
      (mul_le_mul_of_nonneg_left (G.jump_large (G.radius L)) (by norm_num)).trans
        (blend_ge G.kpos hc)
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans (by change G.accuracy L ≤ 2*G.accuracy L; linarith [G.acc_nonneg L])
  unfold Wide
  rw [lt_div_iff₀ hq',mul_right_comm,← pow_succ]
  apply lt_of_le_of_lt _ h
  exact mul_le_mul (pow_le_pow_right₀ hq (by decide : 2+1 ≤ 4))
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left he (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (by positivity)

variable {G} {K : ℝ}

theorem Excludes.clean (h : G.Excludes K) (hl : G.Long (G.limit K)) :
    ∃ bad : α → Finset ℕ, G.Clean (G.limit K) bad ∧
      ∀ x, (bad x).card ≤ 2*paletteSize ι (G.height (G.limit K)) := by
  classical
  let L := G.limit K
  let A := (box (G.height L) (0 : ι → ℝ)).filter
    (fun u => u ≠ 0 ∧ ∀ i, |(u i:ℝ)| ≤ G.height L)
  have hU : 1 ≤ 2*G.Q := by linarith [show 1 ≤ G.Q from G.pos.hQ]
  have hx (x : α) := Forbidden.finite (c := G.h*G.X x) (f := G.test x) G.pos.prime
    (fun p hp => (G.pos.band p hp).2) hU hl A
    (fun u hu => h x u (mem_filter.mp hu).2.1 (mem_filter.mp hu).2.2)
  choose bad hbad hsep using hx
  refine ⟨bad,?_,fun x => (hbad x).trans (Nat.mul_le_mul_left _ ?_)⟩
  · intro x u hne hu
    exact hsep x u (mem_filter.mpr ⟨mem_box (fun i => by simpa using hu i),hne,hu⟩)
  exact (card_filter_le _ _).trans (box_card _ _).le

def setup (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) : Geometry α ι :=
  G.geometry (startCost G.d K) (G.limit K)
    ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide hl)

def marking (G : Charts α ι) (K : ℝ) (hl : G.Long (G.limit K)) (bad : α → Finset ℕ)
    (hc : G.Clean (G.limit K) bad) : Separation (G.setup K hl) :=
  separation ((by norm_num : (1:ℝ)/10 ≤ 1).trans (startCost_ge _ _)) (G.long_wide hl) hc hl

lemma moves_eq (hl : G.Long (G.limit K)) (i : ℕ) :
    (G.setup K hl).start.radii (G.setup K hl).start.initial i = G.moves K i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [System.radii_succ,ih]
    rfl

theorem fits (hl : G.Long (G.limit K)) (hN : 1 ≤ G.pos.N)
    (hbig : 2 ≤ G.pos.N^((3:ℝ)/10000)) (hc : (G.load K:ℝ) ≤ G.pos.N^((4:ℝ)/100))
    (he : G.Excludes K) : ∃ S : Separation (G.setup K hl), Fits S := by
  obtain ⟨bad,hclean,hbad⟩ := he.clean hl
  have hsmall := hc.trans (Real.rpow_le_rpow_of_exponent_le hN (show (4:ℝ)/100 ≤ 9/10 by norm_num))
  unfold load at hsmall hc
  simp only [Nat.cast_max,max_le_iff] at hsmall hc
  refine ⟨G.marking K hl bad hclean,hN,hbig,?_,hc.1,?_,?_,?_,?_⟩
  · rw [moves_eq]
    exact le_rfl
  · exact hsmall.2.1
  · rw [moves_eq]
    exact hsmall.2.2.1
  · rw [moves_eq]
    have hm := hsmall.2.2.2.1
    rw [Nat.cast_mul,Nat.cast_ofNat] at hm
    exact hm
  intro x
  change ((bad x).card:ℝ) ≤ G.pos.N^((9:ℝ)/10)/2
  have hm := hsmall.2.2.2.2
  have hb : ((bad x).card:ℝ) ≤ ((2*paletteSize ι (G.height (G.limit K)):ℕ):ℝ) := Nat.cast_le.mpr (hbad x)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hm hb
  linarith

variable {E : Edges α} {Y : ℝ}

lemma frame_respects (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) :
    G.pos.Respects E := by
  intro x y p q h
  refine ⟨(hp.labels h).1,(hp.labels h).2,(hp.loc h).trans (le_of_eq (by ring)),?_⟩
  have hH := G.pos.hH
  apply Near.of_abs
  rw [hz]
  simp only [Pi.zero_apply,mul_zero,sub_zero,abs_zero]
  positivity

lemma Input.respects (hi : G.Input K E) (hl : G.Long (G.limit K)) (hK : 0 ≤ K)
    (hp : Positions E G.X G.P Y G.Q) (hz : G.pos.φ = 0) : (G.setup K hl).Respects E := by
  refine ⟨frame_respects hp hz,?_⟩
  intro x y p q h
  obtain ⟨c,A,⟨he⟩⟩ := hi h
  exact ⟨c,_,compare_input hK (hp.labels h).1 (hp.labels h).2 (hp.loc h) he⟩

end Chowla.CentralLift.Charts
