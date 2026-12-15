module

public import Chowla.Divisors.Rare
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset Chowla.Law
namespace Chowla.Divisors

def hits (S : Finset ℕ) (z : ℤ) := S.filter (fun p : ℕ => (p:ℤ) ∣ z)

lemma w_hits (S : Finset ℕ) (z : ℤ) : w S z = ((hits S z).card:ℝ) := w_eq_card _ _

lemma mem_hits {S : Finset ℕ} {p : ℕ} {z : ℤ} :
    p ∈ hits S z ↔ p ∈ S ∧ (p:ℤ) ∣ z := mem_filter

lemma mem_hits_nat {S : Finset ℕ} {p n : ℕ} :
    p ∈ hits S n ↔ p ∈ S ∧ p ∣ n := by
  rw [mem_hits, Int.natCast_dvd_natCast]

lemma hits_sub (S : Finset ℕ) (z : ℤ) : hits S z ⊆ S := filter_subset _ _

/-- The first m prime labels, a tag prime and a bounded cofactor. -/
def Tagged (D m : ℕ) (S T : Finset ℕ) (d : ℕ) : Prop :=
  ∃ h ∈ S.powersetCard m, ∃ r ∈ T, ∃ a ∈ Icc 1 16,
    d = D * (∏ p ∈ h, p) * r * a

structure Separated (D m : ℕ) (S T : Finset ℕ) : Prop where
  pos : 0 < D
  small : ∀ p ∈ S, p.Prime ∧ 16 < p ∧ D < p ∧ m ≤ p
  large : ∀ r ∈ T, r.Prime ∧ 16 < r ∧ D < r ∧ ∀ p ∈ S, p < r

variable {D m d : ℕ} {S T h : Finset ℕ} {r a : ℕ}

lemma Tagged.full (ht : Tagged D m S T d) : D ∣ d := by
  obtain ⟨h,_,r,_,a,_,rfl⟩ := ht
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _

lemma Separated.hits_exact (hs : Separated D m S T) (hh : h ∈ S.powersetCard m)
    (hr : r ∈ T) (ha : a ∈ Icc 1 16) (he : d = D * (∏ p ∈ h, p) * r * a) :
    hits S d = h ∧ hits T d = {r} := by
  have hh' := (mem_powersetCard.mp hh).1
  have hr' := hs.large _ hr
  have hc : ∀ p : ℕ, p.Prime → 16 < p → D < p →
      (p ∣ d ↔ p ∈ h ∨ p = r) := by
    intro p hp hp16 hpD
    have hpn : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt hs.pos hpD
    have hpa : ¬ p ∣ a := Nat.not_dvd_of_pos_of_lt (mem_Icc.mp ha).1
      ((mem_Icc.mp ha).2.trans_lt hp16)
    have hph : p ∣ (∏ t ∈ h, t) ↔ p ∈ h := by
      constructor
      · intro hd
        by_contra hnot
        have hcop : Nat.Coprime p (∏ t ∈ h, t) := Nat.Coprime.prod_right
          (t := h) (s := fun i => i) fun i hi =>
            (Nat.coprime_primes hp (hs.small _ (hh' hi)).1).mpr
              (fun heq => hnot (heq ▸ hi))
        exact hp.coprime_iff_not_dvd.mp hcop hd
      · exact fun hm => dvd_prod_of_mem (fun t => t) hm
    have hpr : p ∣ r ↔ p = r := by
      constructor
      · intro hpd
        by_contra hne
        exact hp.coprime_iff_not_dvd.mp ((Nat.coprime_primes hp hr'.1).mpr hne) hpd
      · intro hpr
        rw [hpr]
    rw [he, hp.dvd_mul, hp.dvd_mul, hp.dvd_mul, hph, hpr]
    simp [hpn, hpa]
  constructor
  · ext p
    rw [mem_hits_nat]
    by_cases hp : p ∈ S
    · obtain ⟨h₁,h₂,h₃,_⟩ := hs.small _ hp
      rw [hc _ h₁ h₂ h₃]
      simp [hp, (hr'.2.2.2 p hp).ne]
    · exact iff_of_false (fun hps => hp hps.1) (fun hph => hp (hh' hph))
  · ext p
    rw [mem_hits_nat, mem_singleton]
    by_cases hp : p ∈ T
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hs.large _ hp
      have hn : p ∉ h := fun hph => (lt_irrefl _) (h₄ p (hh' hph))
      rw [hc _ h₁ h₂ h₃]
      simp [hp,hn]
    · exact iff_of_false (fun hpt => hp hpt.1) (fun hpr => hp (hpr ▸ hr))

lemma Separated.hits_card (hs : Separated D m S T) (ht : Tagged D m S T d) :
    #(hits S d) = m ∧ #(hits T d) = 1 := by
  obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht
  obtain ⟨hs₁,hs₂⟩ := hs.hits_exact hh hr ha he
  rw [hs₁, hs₂, card_singleton]
  exact ⟨(mem_powersetCard.mp hh).2, rfl⟩

lemma tagged_count_le (A : Finset ℕ) (ht : ∀ d ∈ A, Tagged D m S T d) (z : ℤ) :
    w A z ≤ ((#(hits S z)).choose m : ℝ) * w T z * 16 := by
  let good := ((hits S z).powersetCard m ×ˢ (hits T z)) ×ˢ Icc 1 16
  let out : (Finset ℕ × ℕ) × ℕ → ℕ :=
    fun x => D * (∏ p ∈ x.1.1, p) * x.1.2 * x.2
  have sub : hits A z ⊆ good.image out := by
    intro d hd
    obtain ⟨hdA,hdz⟩ := mem_hits.mp hd
    obtain ⟨h,hh,r,hr,a,ha,he⟩ := ht d hdA
    obtain ⟨hh',hc⟩ := mem_powersetCard.mp hh
    have aux : ∀ p : ℕ, p ∣ d → (p:ℤ) ∣ z :=
      fun p hp => (Int.natCast_dvd_natCast.mpr hp).trans hdz
    refine mem_image.mpr ⟨((h,r),a),mem_product.mpr ⟨mem_product.mpr
      ⟨mem_powersetCard.mpr ⟨?_,hc⟩,mem_hits.mpr ⟨hr,aux _ ?_⟩⟩,ha⟩,he.symm⟩
    · intro p hp
      apply mem_hits.mpr
      refine ⟨hh' hp,aux _ ?_⟩
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (dvd_prod_of_mem (fun t => t) hp) _) _) _
    · rw [he]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hn := (card_le_card sub).trans card_image_le
  unfold good at hn
  rw [card_product,card_product,card_powersetCard,Nat.card_Icc] at hn
  rw [w_hits,w_hits]
  exact_mod_cast hn

end Chowla.Divisors
