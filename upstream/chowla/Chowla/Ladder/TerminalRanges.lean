module

public import Chowla.Ladder.Placement
public import Chowla.Ladder.Supply
public import Chowla.Ladder.Envelope

/-! # Terminal positions, powers and masses for every pair of bands -/

@[expose] public section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {X x Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem strip_full (q : ℕ) : strip q 1 = Law.primes q := by
  ext p
  rw [Law.mem_primes]
  constructor
  · intro hp
    exact ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    refine (mem_strip le_rfl).mpr ⟨hp,by exact_mod_cast hl,?_⟩
    rw [Real.rpow_one,mul_comm]
    exact_mod_cast hu

theorem row_full_eq (k : ℕ) : row 1 k = Law.primes (2^k) := strip_full _

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem qbounds (hk : k ∈ lateBins A B (R X)) :
    A * R X ≤ Real.log ((2^k:ℕ):ℝ) ∧ Real.log ((2^k:ℕ):ℝ) ≤ B * R X := by
  have hl : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  refine ⟨(d.in_second hk ⟨le_rfl,hl⟩).1,?_⟩
  push_cast
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg k)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
    (d.late_bounds hk).2

theorem qmass (h : Nearby X x) (hd : 32*(128*B) ≤ R X) (hk : k ∈ lateBins A B (R X)) :
    1/(R x)^5 ≤ mass (Law.primes (2^k)) := by
  have hb := d.B_pos
  have hr : 1 ≤ R X := by linarith [d.positive]
  have hk' : 0 < k := lt_of_lt_of_le (by decide) (d.second.large k hk)
  rw [← row_full_eq]
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (d.second.broad_mass hk)
  have hu := (d.late_bounds hk).2.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hb.le)
  exact le_trans (by linarith) (mass_budget h hr hd)

theorem window (e : Space X J) (h : Nearby X x)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    TerminalWindow x i (2^k) (3*(H*i^(J-1))) (narrow ξ i)
      (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) := by
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  obtain ⟨h₁,h₂⟩ := d.qbounds hk
  have hi' := (d.edge_even hi).2
  have hp : 0 < i := by omega
  have hk' := d.second.large k hk
  have hq : 2 ≤ (2:ℕ)^k :=
    (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hx := h.lo
  have ha := d.exponents.pos
  have hr := d.pos
  refine ⟨h.gt,by linarith [e.large],by omega,hq,?_,by linarith,?_,?_,
    long_enough hh hp (by positivity) hr.le hl h₂ hj,?_,?_,?_,d.qmass h hd' hk⟩
  · linarith [mul_le_mul_of_nonneg_left h.hi ha.le]
  · linarith [mul_le_mul_of_nonneg_left h.hi d.A_pos.le]
  · linarith [mul_le_mul_of_nonneg_left h.lo d.B_pos.le]
  · linarith [e.log_length hp hu hh hh',mul_le_mul_of_nonneg_left h.lo
      (by positivity : 0 ≤ (J:ℝ)+4)]
  · intro p hp
    exact Law.mem_primes.mpr ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (mass_budget h (by linarith [e.large]) hd)) (d.edge_mass hi)

end FixedBands
end Chowla.Ladder
