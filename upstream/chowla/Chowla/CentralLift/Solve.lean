module

public import Chowla.CentralLift.Paths

/-! # Solving the simultaneous congruences on the regular unions -/

@[expose] public section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
namespace Chowla.CentralLift.Marked

variable {α ι : Type*} {F : System α ι} (M : Marked F)
variable {x y : α} {p q k : ℕ} {A B : Finset (Pt α)} {τ σ : Coeff}
variable {S : α → Finset (Pt α)}

/-- Every eligible branch, including all comparisons to a repeated label. -/
def Solves (x : α) (k : ℕ) (A : Finset (Pt α)) (τ : Coeff) : Prop :=
  ∀ ⦃x' r a D⦄, (x',r) ∈ A → r ≠ k → r ∉ M.bad x →
    F.Comp F.limit (x,k) (x',r) a D → Level F.pos.d k (D + shift r τ)

lemma local_solution (hk : k ∈ F.P) (x : α) (hA : F.Cluster F.limit A) :
    ∃ τ, Degree F.pos.d τ ∧ M.Solves x k A τ := by
  let R (r : ℕ) (D : Coeff) := r ≠ k ∧ r ∉ M.bad x ∧
    ∃ x' a, (x',r) ∈ A ∧ F.Comp F.limit (x,k) (x',r) a D
  have hcop (r D) (hR : R r D) : Nat.Coprime r k := by
    obtain ⟨hne,_,x',a,hx',_⟩ := hR
    exact (Nat.coprime_primes (F.pos.prime _ (hA.1 _ hx')) (F.pos.prime _ hk)).mpr hne
  have hcompat (r D) (hR : R r D) (s L) (hS : R s L) :
      Level F.pos.d k (shift r L - shift s D) := by
    obtain ⟨_,hxr,x',a,hx',hD⟩ := hR
    obtain ⟨_,hxs,y',b,hy',hL⟩ := hS
    obtain ⟨e,B,hB⟩ := hA.2 _ hx' _ hy'
    exact M.triangle hk (hA.1 _ hx') (hA.1 _ hy') hxr hxs hD hL hB
  obtain ⟨τ,hτ,hsol⟩ := simultaneous F.pos.d k R hcop hcompat
  exact ⟨τ,hτ,fun _ _ _ _ hv hn hb hd => hsol _ _ ⟨hn,hb,_,_,hv,hd⟩⟩

lemma joint_solution (hk : k ∈ F.P) (W : Finset α)
    (hS : ∀ x ∈ W, F.Cluster F.limit (S x)) :
    ∃ τ : α → Coeff, (∀ x, Degree F.pos.d (τ x)) ∧
      ∀ x ∈ W, M.Solves x k (S x) (τ x) := by
  classical
  have hc (x) : ∃ t, Degree F.pos.d t ∧ (x ∈ W → M.Solves x k (S x) t) := by
    by_cases hx : x ∈ W
    · obtain ⟨t,ht,hs⟩ := M.local_solution hk x (hS x hx)
      exact ⟨t,ht,fun _ => hs⟩
    · exact ⟨0,fun _ _ => rfl,fun h => (hx h).elim⟩
  exact ⟨fun x => (hc x).choose,fun x => (hc x).choose_spec.1,
    fun x hx => (hc x).choose_spec.2 hx⟩

/-- Excluded labels may vary with the vertex. -/
def banned (k : ℕ) (x y : α) := insert k (M.bad x ∪ M.bad y)

lemma label_survives (hB : F.Cluster F.limit B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < B.card) :
    ∃ v ∈ B, v.2 ≠ k ∧ v.2 ∉ M.bad x ∧ v.2 ∉ M.bad y := by
  by_contra! hn
  have hmap (v) (hv : v ∈ B) : v.2 ∈ M.banned k x y := by
    by_cases he : v.2 = k
    · exact mem_insert.mpr (.inl he)
    by_cases hb : v.2 ∈ M.bad x
    · exact mem_insert_of_mem (mem_union_left _ hb)
    exact mem_insert_of_mem (mem_union_right _ (hn v hv he hb))
  have hh : (M.banned k x y).card ≤ 1 + (M.bad x).card + (M.bad y).card := by
    unfold banned
    apply (card_insert_le _ _).trans
    have hm := card_union_le (M.bad x) (M.bad y)
    omega
  apply hbig.not_ge
  apply (card_le_mul_card_image_of_maps_to (f := Prod.snd) hmap (width F.limit)
    (fun a _ => F.thin_cluster hB a)).trans
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right _ hh

lemma along_edge {E : Edges α} {D : Coeff} {c : Hor ι}
    (he : F.Respects E) (hbase : F.base ≤ F.limit)
    (hk : k ∈ F.P) (hxq : q ∉ M.bad x)
    (hxy : (p,q) ∈ E x y) (hD : F.Comp F.limit (x,p) (y,q) c D)
    (hA : F.Cluster F.limit A) (hB : F.Cluster F.limit B) (hx : (x,k) ∈ A) (hy : (y,k) ∈ B)
    (hτ : M.Solves x k A τ) (hσ : M.Solves y k B σ)
    {U : Finset (Pt α)} (hU : U ⊆ B)
    (hbig : (1 + (M.bad x).card + (M.bad y).card) * width F.limit < U.card)
    (hpre : ∀ v ∈ U, ∃ a, (a,v.2) ∈ A ∧ (p,q) ∈ E a v.1) :
    Level F.pos.d k (D + shift q τ - shift p σ) := by
  obtain ⟨v,hv,hne,hrx,hry⟩ := M.label_survives (k := k) (F.cluster_mono hB hU) hbig
  obtain ⟨a,ha,he'⟩ := hpre v hv
  obtain ⟨_,_,hL⟩ := F.D_mono (he.2 he') hbase
  obtain ⟨_,_,h₁⟩ := hA.2 _ hx _ ha
  obtain ⟨_,_,h₂⟩ := hB.2 _ hy _ (hU hv)
  have hr := hB.1 _ (hU hv)
  have hcop := (Nat.coprime_primes (F.pos.prime _ hr) (F.pos.prime _ hk)).mpr hne
  exact correct_edge hcop
    (M.square hk hr (he.1 hxy).1 (he.1 hxy).2.1 hxq hrx hD h₁ h₂ hL)
    (hτ ha hne hrx h₁) (hσ (hU hv) hne hry h₂)

end Chowla.CentralLift.Marked
