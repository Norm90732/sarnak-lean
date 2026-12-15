module

public import Chowla.Entropy.Bins
public import Chowla.Entropy.BinMean
public import Chowla.Entropy.Density
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The residue densities attached to one prime bin -/

@[expose] public section
noncomputable section
open Finset Chowla.Erase
open scoped BigOperators
namespace Chowla.Entropy.Bin
open Haar

variable (b : Bin)

instance : Nonempty b.Letter :=
  Set.Nonempty.to_subtype (show (b.S : Set ℕ).Nonempty from
    card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) b.hm))

def K (t : b.Letter) : ℕ → ℝ := mark t.val
def U (t : b.Letter) (z : ℕ) : ℝ := extra (fun i : b.Letter => i.val) z t
def L : ℕ → ℝ := binWeight (fun i : b.Letter => i.val)
def V (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.K t z
def A (z : ℕ) : ℝ := 𝔼 t : b.Letter, b.U t z

theorem card : Fintype.card b.Letter = b.m := Fintype.card_coe _
theorem m_pos : 0 < b.m := lt_of_lt_of_le (by decide : 0 < 2) b.hm
theorem q_pos : 0 < b.q := modulus_pos b.hp
theorem x_pos : 0 < b.x := zero_lt_one.trans_le b.hx
theorem mass_pos : 0 < b.mass := div_pos (by exact_mod_cast b.m_pos) b.x_pos
theorem cap_pos : 0 < b.cap :=
  div_pos (mul_pos (by norm_num) b.x_pos) (by exact_mod_cast b.m_pos)

theorem q_eq : b.q = ∏ t : b.Letter, t.val := (prod_coe_sort b.S id).symm
theorem prime (t : b.Letter) : t.val.Prime := b.hp _ t.property
theorem coprime : Pairwise (fun i j : b.Letter => i.val.Coprime j.val) :=
  fun i j h => (Nat.coprime_primes (b.prime i) (b.prime j)).mpr (fun he => h (Subtype.ext he))
theorem dvd_q (t : b.Letter) : t.val ∣ b.q := dvd_modulus t.property
theorem small' : ∑ t : b.Letter, (t.val : ℝ)⁻¹ ≤ 1/2 :=
  (sum_coe_sort b.S (fun p => (p : ℝ)⁻¹)).le.trans b.small
theorem hm' : 2 ≤ Fintype.card b.Letter := b.card.symm ▸ b.hm

theorem U_le (t : b.Letter) (z : ℕ) : b.U t z ≤ b.cap := by
  rw [cap, ← b.card]
  exact extra_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z t

theorem L_le (z : ℕ) : b.L z ≤ b.cap^2 := by
  rw [cap, ← b.card]
  exact binWeight_le b.x_pos.le b.hm' b.prime (fun i => b.hi _ i.property) b.small' z

theorem A_le (z : ℕ) : b.A z ≤ b.cap :=
  (expect_le_expect (s := univ) (f := fun i => b.U i z)
    (g := fun _ => b.cap) (fun i _ => b.U_le i z)).trans_eq (Fintype.expect_const _)

theorem mass_cap : b.mass * b.cap = 8 := by
  have h : 0 < (b.m : ℝ) := by exact_mod_cast b.m_pos
  have hx := b.x_pos
  unfold mass cap
  field_simp

theorem mass_le_one : b.mass ≤ 1 := by
  have h : ∑ _t : b.Letter, 1 / (2*b.x) ≤ 1/2 :=
    (sum_le_sum (fun t _ => one_div_le_one_div_of_le
      (show 0 < (t.val : ℝ) by exact_mod_cast (b.prime t).pos) (b.hi _ t.property))).trans
      (by simpa only [one_div] using b.small')
  rw [sum_const, card_univ, b.card, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    div_le_iff₀ (mul_pos (by norm_num) b.x_pos)] at h
  exact div_le_one_of_le₀ (by linarith) b.x_pos.le

theorem cap_big : 8 ≤ b.cap := by
  rw [← b.mass_cap]
  exact mul_le_of_le_one_left b.cap_pos.le b.mass_le_one

theorem L_eq (z : ℕ) : b.L z = 𝔼 t : b.Letter, b.K t z * b.U t z := by
  rw [expect_eq_sum_div_card, card_univ, div_eq_inv_mul]
  rfl

variable {M : ℕ} [NeZero M] (hd : b.q ∣ M)
include hd

theorem K_density (t : b.Letter) : Density M t.val (b.K t) :=
  mark_density ((b.dvd_q t).trans hd)

theorem U_density (t : b.Letter) : Density M b.q (b.U t) := by
  refine ⟨hd, ?_, fun z => extra_nonneg b.prime z t,
    mean_extra M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm' t⟩
  rw [b.q_eq]
  exact (depends_extra _ t).of_dvd (prod_dvd_prod_of_subset _ _ _ (erase_subset _ _))

theorem L_density : Density M b.q b.L := by
  refine ⟨hd, ?_, binWeight_nonneg b.prime,
    mean_binWeight M b.prime Subtype.val_injective (fun i => (b.dvd_q i).trans hd) b.hm'⟩
  rw [b.q_eq]
  exact depends_binWeight _

omit hd in
private theorem uniform_sum : ∑ _t : b.Letter, (b.m : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, b.card, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast b.m_pos.ne')

omit hd in
theorem V_eq : b.V = mixture (fun _ => (b.m : ℝ)⁻¹) b.K := by
  funext z
  simp only [V, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

omit hd in
theorem A_eq : b.A = mixture (fun _ => (b.m : ℝ)⁻¹) b.U := by
  funext z
  simp only [A, mixture, ← mul_sum, expect_eq_sum_div_card, card_univ, b.card, div_eq_inv_mul]

theorem V_density : Density M b.q b.V := by
  rw [b.V_eq]
  exact density_mixture hd b.dvd_q (fun _ => by positivity) b.uniform_sum (b.K_density hd)

theorem A_density : Density M b.q b.A := by
  rw [b.A_eq]
  exact density_mixture hd (fun _ => dvd_refl _) (fun _ => by positivity)
    b.uniform_sum (b.U_density hd)

theorem second_A : second M b.A ≤ b.cap := (b.A_density hd).second_le b.A_le

theorem second_V : second M b.V ≤ b.cap := by
  rw [b.V_eq]
  have h := second_mixture_le b.coprime (fun _ => by positivity) b.uniform_sum (b.K_density hd)
    (δ := b.cap / 4) (by
      intro i
      have hi := ((b.K_density hd i).second_le (mark_le i.val)).trans (b.hi _ i.property)
      have hm : (0 : ℝ) < b.m := by exact_mod_cast b.m_pos
      unfold cap
      field_simp
      linarith)
  exact h.trans (by linarith [b.cap_big])

end Chowla.Entropy.Bin

