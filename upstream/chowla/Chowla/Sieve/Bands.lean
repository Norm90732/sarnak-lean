module

public import Chowla.Sieve.Dyadic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-! # Disjoint prime bands, increasing by repeated squaring -/

@[expose] public section
noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.Sieve

def edge (R j : ℕ) : ℕ := 2 ^ (R * 2^j)

lemma edge_pos (R j : ℕ) : 0 < edge R j := by unfold edge; positivity

lemma edge_mono (R : ℕ) : Monotone (edge R) := by
  intro a b hab
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left R (Nat.pow_le_pow_right
    (by decide) hab))

@[simp] lemma edge_zero (R : ℕ) : edge R 0 = 2^R := by simp [edge]

lemma edge_succ (R j : ℕ) : edge R (j+1) = 2 ^ (2 * (R * 2^j)) := by
  unfold edge
  rw [pow_succ]
  congr 1
  ring

abbrev PrimesTo (z : ℕ) := ↥(Nat.primesLE z)

variable {R k j z : ℕ}

lemma index_prime (p : PrimesTo z) : Nat.Prime p.val := Nat.prime_of_mem_primesLE p.property

lemma index_coprime (p q : PrimesTo z) (h : p ≠ q) : p.val.Coprime q.val :=
  (Nat.coprime_primes (index_prime p) (index_prime q)).mpr (fun h' => h (Subtype.ext h'))

def band (R z j : ℕ) : Finset (PrimesTo z) :=
  univ.filter fun p => edge R j < p.val ∧ p.val ≤ edge R (j+1)

lemma mem_band (p : PrimesTo z) :
    p ∈ band R z j ↔ edge R j < p.val ∧ p.val ≤ edge R (j+1) := by simp [band]

lemma image_band (h : edge R (j+1) ≤ z) :
    (band R z j).image Subtype.val =
    Nat.primesLE (edge R (j+1)) \ Nat.primesLE (edge R j) := by
  ext p
  constructor
  · intro hp
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    obtain ⟨hl, hr⟩ := (mem_band _).mp ha
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hr, index_prime a⟩,
      fun h' => hl.not_ge (Nat.mem_primesLE.mp h').1⟩
  · intro hp
    obtain ⟨h₁, h₂⟩ := mem_sdiff.mp hp
    obtain ⟨hle, hp'⟩ := Nat.mem_primesLE.mp h₁
    let a : PrimesTo z := ⟨p, Nat.mem_primesLE.mpr ⟨hle.trans h, hp'⟩⟩
    refine mem_image.mpr ⟨a, (mem_band _).mpr ⟨?_, hle⟩, rfl⟩
    exact lt_of_not_ge fun ha => h₂ (Nat.mem_primesLE.mpr ⟨ha, hp'⟩)

lemma band_disjoint {a b : ℕ} (R z : ℕ) (h : a ≠ b) :
    Disjoint (band R z a) (band R z b) := by
  refine disjoint_left.mpr fun p ha hb => ?_
  obtain ⟨hal, har⟩ := (mem_band _).mp ha
  obtain ⟨hbl, hbr⟩ := (mem_band _).mp hb
  rcases lt_or_gt_of_ne h with hab | hba
  · exact hbl.not_ge (har.trans (edge_mono R hab))
  · exact hal.not_ge (hbr.trans (edge_mono R hba))

lemma card_band_le (R z j : ℕ) : (band R z j).card ≤ edge R (j+1) := by
  calc
    _ = ((band R z j).image Subtype.val).card :=
      (card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Icc 1 (edge R (j+1))).card := by
      apply card_le_card
      intro p hp
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
      exact mem_Icc.mpr ⟨(index_prime a).one_le, ((mem_band _).mp ha).2⟩
    _ = _ := by simp

lemma band_recip (hR : 0 < R) (h : edge R (j+1) ≤ z) :
    (∑ p ∈ band R z j, (p.val : ℝ)⁻¹) ≤ 4 := by
  rw [← sum_image (f := fun p : ℕ => (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h,
    ← recip_sub (edge_mono R (Nat.le_succ j)), edge_succ]
  exact recip_band (m := R * 2^j) (by positivity)

lemma band_density (h : edge R (j+1) ≤ z) :
    density Subtype.val (band R z j) * density id (Nat.primesLE (edge R j)) =
      density id (Nat.primesLE (edge R (j+1))) := by
  unfold density
  rw [← prod_image (f := fun p : ℕ => 1 - (p : ℝ)⁻¹) (g := Subtype.val)
    Subtype.val_injective.injOn, image_band h]
  exact prod_sdiff (Nat.primesLE_mono (edge_mono R (Nat.le_succ j)))

lemma band_density_prod (h : edge R k ≤ z) :
    (∏ j ∈ range k, density Subtype.val (band R z j)) * density id (Nat.primesLE (2^R)) =
      density id (Nat.primesLE (edge R k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, mul_comm _ (density _ (band R z k)), mul_assoc,
      ih ((edge_mono R (Nat.le_succ k)).trans h), band_density h]

/-- The blocks are indexed upwards from the small-prime end. -/
def bands (R k : ℕ) (i : Fin k) : Finset (PrimesTo (edge R k)) := band R (edge R k) i.val

def depth (R k : ℕ) (i : Fin k) : ℕ := R + (k - 1 - i.val)

def sieve (R k : ℕ) : ℕ → ℝ := majorant Subtype.val (bands R k) (depth R k)

lemma bands_disjoint (R k : ℕ) (i j : Fin k) (h : i ≠ j) :
    Disjoint (bands R k i) (bands R k j) :=
  band_disjoint _ _ (fun he => h (Fin.ext he))

lemma sieve_nonneg (R k n : ℕ) : 0 ≤ sieve R k n :=
  majorant_nonneg (fun p => (index_prime p).two_le) _ _ _

/-- Explicit domination in terms of the top prime cut-off. -/
theorem sieve_prime {n : ℕ} (hR : 0 < R) (hp : n.Prime) (hn : edge R k < n) :
    Real.log (edge R k) ≤ sieve R k n * (Real.exp 10 * (R : ℝ)^8) := by
  have he : sieve R k n = (∏ i : Fin k, density Subtype.val (bands R k i))⁻¹ :=
    majorant_prime _ (fun p => (index_prime p).two_le) hp
      (fun _ p _ => (Nat.le_of_mem_primesLE p.property).trans_lt hn)
  have hd : (∏ i : Fin k, density Subtype.val (bands R k i)) *
      density id (Nat.primesLE (2^R)) = density id (Nat.primesLE (edge R k)) := by
    unfold bands
    rw [Fin.prod_univ_eq_prod_range (fun i => density Subtype.val (band R (edge R k) i))]
    exact band_density_prod le_rfl
  refine (euler_lower _ (edge_pos R k)).trans ?_
  rw [← hd, mul_inv, ← he]
  exact mul_le_mul_of_nonneg_left (inv_density_prefix hR) (sieve_nonneg R k n)

end Chowla.Sieve
