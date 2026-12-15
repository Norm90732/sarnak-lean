module

public import Chowla.Entropy.Haar
public import Chowla.Entropy.Caps
public import Chowla.Rows.Flags

/-! # Arithmetic of a single bin -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase Chowla.Rows
open scoped BigOperators
namespace Chowla.Entropy

variable {T : Type*} [Fintype T] [DecidableEq T] {r : T → ℕ}

theorem extra_flags (r : T → ℕ) (t : T) :
    Flags ((univ.erase t).image r) (fun z => extra r z t) := by
  intro x y h
  have he (s : T) (hs : s ∈ univ.erase t) : r s ∣ x ↔ r s ∣ y :=
    h (r s) (mem_image_of_mem _ hs)
  unfold extra extraMark
  refine congrArg (_ * ·) <| sum_congr rfl fun s hs => ?_
  have hm : mark (r s) x = mark (r s) y := by simp only [mark, he s hs]
  dsimp only
  rw [hm]
  refine congrArg (_ * ·) <| prod_congr rfl fun j hj => ?_
  simp only [exclusion, he j (mem_erase.mp hj).2]

theorem binWeight_flags (r : T → ℕ) :
    Flags (univ.image r) (binWeight r) := by
  intro x y h
  unfold binWeight
  refine congrArg (_ * ·) <| sum_congr rfl fun t ht => ?_
  have he : extra r x t = extra r y t :=
    extra_flags r t _ _ fun p hp => h p (image_mono r (erase_subset _ _) hp)
  simp only [he, mark, h (r t) (mem_image_of_mem _ ht)]

namespace Haar

theorem of_flags {S : Finset ℕ} {F : ℕ → ℝ} {m : ℕ}
    (h : Flags S F) (hd : ∀ p ∈ S, p ∣ m) : Depends m F := by
  intro x y he
  refine h x y fun p hp => ?_
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    show x % p = y % p from he.of_dvd (hd p hp)]

theorem depends_extra (r : T → ℕ) (t : T) :
    Depends (∏ i ∈ univ.erase t, r i) (fun z => extra r z t) := by
  refine of_flags (extra_flags r t) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

theorem depends_binWeight (r : T → ℕ) : Depends (∏ i, r i) (binWeight r) := by
  refine of_flags (binWeight_flags r) (fun p hp => ?_)
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
  exact dvd_prod_of_mem _ hi

variable (M : ℕ) [NeZero M]

theorem mean_extra (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) (t : T) :
    mean M (fun z => extra r z t) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (s : T) :
      mean M (fun z => mark (r s) z * ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z) = 1 := by
    let S := (univ.erase t).erase s
    have hcop : (r s).Coprime (∏ j ∈ S, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    have he := Depends.prod (q := r) (F := fun i => exclusion (r i)) S
      (fun i _ => Depends.exclusion (r i))
    rw [mean_mul M (hd s) (prod_dvd M hc hd S) hcop (Depends.mark _) he,
      mean_mark M (hd s), mean_prod M hc hd (fun i => Depends.exclusion (r i))]
    simp only [mean_exclusion M (hp _) (hd _), prod_const_one, one_mul]
  have hcard : (1 : ℝ) < Fintype.card T := by
    exact_mod_cast (show 1 < Fintype.card T by omega)
  unfold extra extraMark
  rw [mean_const_mul, mean_sum M _ (fun s z => mark (r s) z *
    ∏ j ∈ (univ.erase t).erase s, exclusion (r j) z)]
  simp only [hmain, sum_const, card_erase_of_mem (mem_univ t), card_univ,
    nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card T by omega), Nat.cast_one]
  exact inv_mul_cancel₀ (sub_pos.mpr hcard).ne'

theorem mean_binWeight (hp : ∀ i, (r i).Prime) (hi : Function.Injective r)
    (hd : ∀ i, r i ∣ M) (hm : 2 ≤ Fintype.card T) :
    mean M (binWeight r) = 1 := by
  have hc : Pairwise (fun i j => (r i).Coprime (r j)) :=
    fun i j h => (Nat.coprime_primes (hp i) (hp j)).mpr (hi.ne h)
  have hmain (t : T) : mean M (fun z => mark (r t) z * extra r z t) = 1 := by
    have hcop : (r t).Coprime (∏ j ∈ univ.erase t, r j) :=
      Nat.Coprime.prod_right fun _ hj => hc (Ne.symm (mem_erase.mp hj).1)
    rw [mean_mul M (hd t) (prod_dvd M hc hd _) hcop (Depends.mark _) (depends_extra r t),
      mean_mark M (hd t), mean_extra M hp hi hd hm t, one_mul]
  unfold binWeight
  rw [mean_const_mul, mean_sum M _ (fun t z => mark (r t) z * extra r z t)]
  simp only [hmain, sum_const, card_univ, nsmul_eq_mul, mul_one]
  exact inv_mul_cancel₀ (by exact_mod_cast (show Fintype.card T ≠ 0 by omega))

end Haar
end Chowla.Entropy

