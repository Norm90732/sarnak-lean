module

public import Chowla.MarkedArithmetic.Patterns
public import Chowla.MarkedArithmetic.CRT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

variable {ι κ : Type} {P U H N : ℝ}

def rad (S : Finset ℕ) := ∏ p ∈ S,p

lemma rad_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) : 0 < rad S :=
  prod_pos fun _p hp => (hs _ hp).pos

lemma rad_dvd {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) {x : ℤ}
    (h : ∀ p ∈ S, (p:ℤ) ∣ x) : (rad S:ℤ) ∣ x := by
  rw [rad,Nat.cast_prod]
  exact prod_dvd_of_coprime (s := fun p : ℕ => (p:ℤ))
    (fun p hp q hq hn => ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hn).isCoprime) h

lemma cost_bound (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) :
    (rad S:ℝ)⁻¹ ≤ cost R S := by
  rw [rad,Nat.cast_prod,← prod_inv_distrib]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp
  unfold exceptionalCost
  split
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (hs p hp).pos)
  · exact le_rfl

lemma cost_saving (R S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime)
    {p : ℕ} (hpr : p ∈ R) (hp : p ∈ S) (hl : P ≤ p) (hp0 : 0 < P) :
    (rad S:ℝ)⁻¹ ≤ P⁻¹ * cost R S := by
  have he : rad S = p*rad (S.erase p) := (mul_prod_erase _ _ hp).symm
  have hc : cost R S = cost R (S.erase p) := by
    unfold cost
    rw [← mul_prod_erase S _ hp,show exceptionalCost R p = 1 from ite_eq_left hpr,one_mul]
  rw [he,hc,Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp0 hl)
    (cost_bound _ _ (fun q hq => hs _ (mem_of_mem_erase hq))) (by positivity) (by positivity)

variable [Fintype ι] {A : ι → Finset ℕ}

lemma Data.rad_mod (h : Data A P U H N) (v : Tuple A) :
    rad (primes v) ∣ modulus v := by
  apply Int.natCast_dvd_natCast.mp
  apply rad_dvd (fun p hp => (h.mem v hp).1)
  intro p hp
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
  exact Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun i => (v i:ℕ)) hi)

lemma Data.repeated (h : Data A P U H N) (v : Tuple A) {i j : ι} (hne : i ≠ j)
    (he : (v i:ℕ) = v j) :
    (v i:ℕ) * rad (primes v) ∣ modulus v := by
  classical
  have ha : rad (primes v) ∣ ∏ k ∈ univ.erase i, (v k:ℕ) := by
    apply Int.natCast_dvd_natCast.mp
    apply rad_dvd (fun p hp => (h.mem v hp).1)
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    apply Int.natCast_dvd_natCast.mpr
    by_cases hki : k = i
    · rw [hki,he]
      exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hne.symm,mem_univ _⟩)
    · exact dvd_prod_of_mem (fun k => (v k:ℕ)) (mem_erase.mpr ⟨hki,hk⟩)
  rw [modulus,← mul_prod_erase _ _ (mem_univ i)]
  exact mul_dvd_mul_left _ ha

lemma Data.repeated_saving (h : Data A P U H N) (R : Finset ℕ) (v : Tuple A)
    {i j : ι} (hne : i ≠ j) (he : (v i:ℕ) = v j) :
    (modulus v:ℝ)⁻¹ ≤ P⁻¹ * cost R (primes v) := by
  have hp : 0 < P := zero_lt_one.trans_le h.ppos
  have hv : 0 < (v i:ℕ) * rad (primes v) :=
    Nat.mul_pos (h.prime i _ (v i).property).pos (rad_pos (fun p hp => (h.mem v hp).1))
  have hle := Nat.le_of_dvd (h.mod_pos v) (h.repeated v hne he)
  apply (inv_anti₀ (Nat.cast_pos.mpr hv) (Nat.cast_le.mpr hle)).trans
  rw [Nat.cast_mul,mul_inv]
  exact mul_le_mul (inv_anti₀ hp (h.minimum i _ (v i).property))
    (cost_bound _ _ (fun p hp => (h.mem v hp).1)) (by positivity) (by positivity)

end Chowla.MarkedArithmetic
