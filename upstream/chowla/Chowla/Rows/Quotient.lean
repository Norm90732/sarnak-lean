module

public import Chowla.Rows.Error
public import Chowla.Law.Swap
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Comparison of a marked upper block with a divided lower block -/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {N H e k l : ℕ}

/-- The lower starting point of a row. -/
def origin (e n : ℕ) := (n+(e-1))/e

theorem dvd_at_remainder (e n v : ℕ) : e ∣ n + v ↔ e ∣ n + (v%e) := by
  have he : n + v = n + (v%e) + e*(v/e) := by rw [add_assoc, Nat.mod_add_div]
  rw [he]
  exact Nat.dvd_add_left (dvd_mul_right _ _)

theorem origin_eq {n r : ℕ} (hr : r < e) (hd : e ∣ n + r) :
    origin e n = (n+r)/e := by
  unfold origin
  apply Nat.div_eq_of_lt_le
  · rw [Nat.div_mul_cancel hd]
    omega
  rw [add_mul, Nat.div_mul_cancel hd, one_mul]
  omega

theorem hit_identity (he : 0 < e) {n v : ℕ} (hd : e ∣ n + v) :
    n + v = e * (origin e n + v/e) := by
  have h := (dvd_at_remainder _ _ _).mp hd
  rw [origin_eq (Nat.mod_lt _ he) h, mul_add, Nat.mul_div_cancel' h, add_assoc, Nat.mod_add_div]

theorem sum_quotient (he : 0 < e) (hn : N ≤ e*H) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    ∑ i : Fin N, F (index he hn i) ≤ (e:ℝ) * ∑ j : Fin H, F j := by
  let ι (i : Fin N) : Fin e × Fin H := (⟨i.val%e,Nat.mod_lt _ he⟩, index he hn i)
  have hi : Function.Injective ι := by
    intro i j hij
    have ha : i.val%e = j.val%e := congrArg (fun x => x.1.val) hij
    have hb : i.val/e = j.val/e := congrArg (fun x => x.2.val) hij
    exact Fin.ext ((Nat.mod_add_div i.val e).symm.trans (by rw [ha, hb, Nat.mod_add_div]))
  calc
    _ = ∑ t ∈ univ.image ι, F t.2 := (sum_image hi.injOn).symm
    _ ≤ ∑ t : Fin e × Fin H, F t.2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hF _)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [nsmul_eq_mul]

theorem expect_quotient (he : 0 < e) (hn : N ≤ e*H) (hN : 0 < N) (hH : 0 < H)
    (hl : e*H ≤ 3*N) (F : Fin H → ℝ) (hF : ∀ i, 0 ≤ F i) :
    (𝔼 i : Fin N, F (index he hn i)) ≤ 3 * 𝔼 j : Fin H, F j := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, card_univ, card_univ,
    Fintype.card_fin, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (sum_quotient he hn F hF) (Nat.cast_nonneg N : (0:ℝ) ≤ N)).trans ?_
  have he' : (e:ℝ) * H ≤ 3 * N := by exact_mod_cast hl
  have hs : 0 ≤ ∑ i, F i := sum_nonneg (fun _ _ => hF _)
  field_simp
  linarith only [mul_le_mul_of_nonneg_right he' hs]

theorem slice_bound (u : Cut) (he : 0 < e) (hkl : k ≤ e*l) (v : ℕ) {F : Obs}
    (hf : Bdd F) (hp : ∀ X n, 0 ≤ F X n) :
    I u k (fun X n => Erase.mark e (n+v) * F X (origin e n)) ≤ (e:ℝ) * I u l F := by
  let G : Obs := fun X n => if e ∣ n then F X (n/e) else 0
  have hg : Bdd G := Swap.bdd_guard_dvd e (hf.comp (· / e))
  have h0 (X n) : 0 ≤ G X n := by unfold G; split <;> simp [hp]
  have heq (X n) : Erase.mark e (n+v) * F X (origin e n) = (e:ℝ) * G X (n+v%e) := by
    by_cases h : e ∣ n+v
    · have hd := (dvd_at_remainder _ _ _).mp h
      simp only [Erase.mark, G, h, hd, ite_true, origin_eq (Nat.mod_lt _ he) hd]
    have hd := mt (dvd_at_remainder e n v).mpr h
    simp [Erase.mark, G, h, hd]
  simp_rw [heq]
  rw [I_const_mul u k _ (hg.comp (· + v%e)), I_shift u k hg]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact (I_prefix u hkl hg h0).trans_eq (I_slice u l F he)

def pull (he : 0 < e) (hn : N ≤ e*H) (a : Block H) : Block N :=
  fun X n v => L e * a X (origin e n) (index he hn v)

theorem one_pull (he : 0 < e) (hn : N ≤ e*H) {a : Block H} (ha : One a) :
    One (pull he hn a) := by
  intro X n i
  rw [pull, abs_mul, abs_L_eq he, one_mul]
  exact ha _ _ _

def divided (H e : ℕ) (Y : Obs) : Block H :=
  fun X n i => L e * Y X (e*(n+i.val))

theorem one_divided (H : ℕ) (he : 0 < e) {Y : Obs} (hy : UnitBound Y) :
    One (divided H e Y) := by
  intro X n i
  rw [divided, abs_mul, abs_L_eq he, one_mul]
  exact hy _ _

end Chowla.Rows
