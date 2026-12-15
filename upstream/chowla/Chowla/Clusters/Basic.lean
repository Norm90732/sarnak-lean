module

public import Chowla.Clusters.Packing
public import Chowla.Lift.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Geometry of labelled real points

The diameter test uses the unnormalized locations pX and real
representatives of phases modulo one. Its two inequalities are
exactly the location and frequency bounds of §A.24.
-/

@[expose] public section

noncomputable section
open Finset Chowla.Lift
namespace Chowla.Clusters

structure Frame (α : Type*) where
  d : ℕ
  Q : ℝ
  H : ℝ
  P : Finset ℕ
  X : α → ℝ
  φ : α → ℝ
  hQ : 1 ≤ Q
  hH : 0 < H
  prime : ∀ p ∈ P, p.Prime
  band : ∀ p ∈ P, Q ≤ p ∧ (p : ℝ) ≤ 2*Q
  sep : ∀ x y, x ≠ y → 1 ≤ |X x - X y|

/-- Maximum number of positions of one label in a window of radius CQ. -/
def width (C : ℝ) : ℕ := ⌊2*C⌋₊ + 1

lemma width_mono {C D : ℝ} (h : C ≤ D) : width C ≤ width D :=
  Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1

lemma width_pos (C : ℝ) : 0 < width C := Nat.succ_pos _

namespace Frame

variable {α : Type*} (F : Frame α)

def loc (z : Pt α) : ℝ := z.2 * F.X z.1

def D (C : ℝ) (u v : Pt α) : Prop :=
  |F.loc u - F.loc v| ≤ C * F.Q ∧
  Near ((v.2 : ℝ)^F.d * F.φ u.1 - (u.2 : ℝ)^F.d * F.φ v.1) (C / F.H)

def Cluster (C : ℝ) (S : Finset (Pt α)) : Prop :=
  (∀ z ∈ S, z.2 ∈ F.P) ∧ (∀ u ∈ S, ∀ v ∈ S, F.D C u v)

/-- A common dilation of the radius for joining and for transport. -/
def grow (C : ℝ) : ℝ := 6 * (2 : ℝ)^F.d * C

/-- Explicit smallness sufficient for all coprimality arguments at radius C. -/
def Small (C : ℝ) : Prop :=
  2 * (2*F.Q)^F.d * (3 * (2*F.Q)^F.d * (C / F.H)) < 1

lemma Qpos : 0 < F.Q := lt_of_lt_of_le zero_lt_one F.hQ

lemma label_pos {p : ℕ} (hp : p ∈ F.P) : (0 : ℝ) < p :=
  F.Qpos.trans_le (F.band p hp).1

lemma grow_ge {C : ℝ} (hC : 0 ≤ C) : 6*C ≤ F.grow C := by
  have h := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := F.d)
  exact mul_le_mul_of_nonneg_right (by linarith) hC

lemma le_grow {C : ℝ} (hC : 0 ≤ C) : C ≤ F.grow C :=
  le_trans (by linarith : C ≤ 6*C) (F.grow_ge hC)

lemma grow_nonneg {C : ℝ} (hC : 0 ≤ C) : 0 ≤ F.grow C := hC.trans (F.le_grow hC)

lemma small_mono {C R : ℝ} (h : C ≤ R) (hs : F.Small R) : F.Small C := by
  have hq := F.Qpos
  have hh := F.hH
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h hh.le) (by positivity))
    (by positivity)) hs

lemma symm {C : ℝ} {u v : Pt α} (h : F.D C u v) : F.D C v u := by
  refine ⟨by rw [abs_sub_comm]; exact h.1, ?_⟩
  simpa only [neg_sub] using h.2.neg

lemma D_mono {C R : ℝ} {u v : Pt α} (h : F.D C u v) (hle : C ≤ R) : F.D R u v :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hle F.Qpos.le),
    h.2.mono (div_le_div_of_nonneg_right hle F.hH.le)⟩

lemma cluster_mono {C : ℝ} {S T : Finset (Pt α)} (h : F.Cluster C S) (ht : T ⊆ S) :
    F.Cluster C T :=
  ⟨fun z hz => h.1 z (ht hz), fun u hu v hv => h.2 u (ht hu) v (ht hv)⟩

variable {C : ℝ}

lemma card_loc (S : Finset α) {p : ℕ} (hp : p ∈ F.P) (a : ℝ)
    (h : ∀ x ∈ S, |(p : ℝ) * F.X x - a| ≤ C * F.Q) :
    S.card ≤ width C := by
  let f (x : α) := F.X x - a / p + C
  have hi (x) (hx : x ∈ S) : 0 ≤ f x ∧ f x ≤ 2*C := by
    have hc := (abs_nonneg _).trans (h x hx)
    have hC : 0 ≤ C := nonneg_of_mul_nonneg_left hc F.Qpos
    have hm := (h x hx).trans (mul_le_mul_of_nonneg_left (F.band p hp).1 hC)
    have hxx : |F.X x - a / p| ≤ C := by
      apply le_of_mul_le_mul_left _ (F.label_pos hp)
      rw [← abs_of_pos (F.label_pos hp), ← abs_mul, abs_of_pos (F.label_pos hp),
        mul_sub, mul_div_cancel₀ _ (F.label_pos hp).ne', mul_comm (p : ℝ) C]
      exact hm
    obtain ⟨hl, hu⟩ := abs_le.mp hxx
    unfold f
    constructor <;> linarith
  rw [← card_range (width C)]
  apply card_le_card_of_injOn (fun x => ⌊f x⌋₊)
  · intro x hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hi x hx).2))
  · intro x hx y hy he
    change ⌊f x⌋₊ = ⌊f y⌋₊ at he
    have hl := Nat.floor_le (hi x hx).1
    have hu := Nat.lt_floor_add_one (f x)
    rw [he] at hl hu
    have hv := Nat.floor_le (hi y hy).1
    have hw := Nat.lt_floor_add_one (f y)
    by_contra hne
    apply (F.sep x y hne).not_gt
    have heq : F.X x - F.X y = f x - f y := by unfold f; ring
    rw [heq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

lemma thin_loc (S : Finset (Pt α)) (a : ℝ)
    (hl : ∀ z ∈ S, z.2 ∈ F.P) (h : ∀ z ∈ S, |F.loc z - a| ≤ C*F.Q) :
    Thin S (width C) := by
  classical
  intro p
  by_cases hp : p ∈ F.P
  · let T := S.filter fun z => z.2 = p
    have hi : Set.InjOn Prod.fst (T : Set (Pt α)) := by
      intro z hz w hw he
      exact Prod.ext he ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    rw [← card_image_of_injOn hi]
    apply F.card_loc _ hp a
    intro x hx
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hx
    rw [← (mem_filter.mp hz).2]
    exact h z (mem_filter.mp hz).1
  · have he : S.filter (fun z => z.2 = p) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      exact hp ((mem_filter.mp hz).2 ▸ hl z (mem_filter.mp hz).1)
    simp [he]

lemma thin_cluster {S : Finset (Pt α)} (hc : F.Cluster C S) : Thin S (width C) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · intro p
    simp
  exact F.thin_loc S (F.loc z) hc.1 fun u hu => (hc.2 u hu z hz).1

variable [Fintype α]

def pool : Finset (Pt α) := univ ×ˢ F.P

@[simp] lemma mem_pool {z : Pt α} : z ∈ F.pool ↔ z.2 ∈ F.P := by simp [pool]

@[simp] lemma card_pool : F.pool.card = Fintype.card α * F.P.card := by simp [pool]

def window (C a : ℝ) : Finset (Pt α) :=
  F.pool.filter fun z => |F.loc z - a| ≤ C * F.Q

@[simp] lemma mem_window {z : Pt α} {a : ℝ} :
    z ∈ F.window C a ↔ z.2 ∈ F.P ∧ |F.loc z - a| ≤ C * F.Q := by
  simp [window]

lemma card_window (C a : ℝ) :
    (F.window C a).card ≤ width C * F.P.card := by
  have hl : ∀ z ∈ F.window C a, z.2 ∈ F.P := fun _ h => (F.mem_window.mp h).1
  have ht := F.thin_loc (F.window C a) a hl (fun _ h => (F.mem_window.mp h).2)
  exact card_le_mul_card_image_of_maps_to (f := Prod.snd) hl _ (fun p _ => ht p)

end Frame
end Chowla.Clusters
