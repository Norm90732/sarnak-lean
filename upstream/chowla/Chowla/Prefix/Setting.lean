module

public import Chowla.Prefix.Construction
public import Chowla.Rows.Setting
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Arithmetic setting for the suffix rows

A single factorial can be used for all complete-period integrals. Only
the smaller prefix modulus is exposed to the row decoder.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)

namespace Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → Slot} {Q P K : ℕ}
    (G : Scale s Q P K) (Z : Seed Q)

theorem W_period (a : Label s) :
    Haar.Depends (3*K).factorial ((G.family Z).W a) :=
  (Z.weight_period.of_dvd G.seed_dvd).mul
    ((Fixed.L_dep (chosen s a)).of_dvd (G.chosen_dvd a))

theorem W_mul {d : ℕ} (hd : (3*K).factorial.Coprime d) (a : Label s) (n : ℕ) :
    (G.family Z).W a (d*n) = (G.family Z).W a n :=
  congrArg₂ (· * ·) (Z.weight_mul (hd.of_dvd_left G.seed_dvd).symm n)
    ((Fixed.L_flags (chosen s a)).mul (fun _ hr =>
      hd.of_dvd_left ((Fixed.prime_dvd_q _ hr).trans (G.chosen_dvd a))) n)

theorem W_mean_le {M : ℕ} [NeZero M] (hm : (3*K).factorial ∣ M) (a : Label s) :
    Haar.mean M ((G.family Z).W a) ≤ 1 := by
  have hd := G.seed_dvd.trans hm
  have hq := (G.chosen_dvd a).trans hm
  have h := Haar.mean_mul M hd hq
    (G.seed_coprime.of_dvd_right (StageBins.chosen_q_dvd s a)) Z.weight_period
    (Fixed.L_dep (chosen s a))
  rw [((G.separate.fixed a).L_density hq).integral, mul_one] at h
  exact h.le.trans ((Haar.mean_mono M Z.weight_le).trans_eq (Z.uncut_mean hd))

end Scale

namespace Scheduled

variable {Q P N : ℕ} {A : Finset ℕ} {U V ε δ R₀ ξ : ℝ} {J : Type*} [Fintype J]

/-- The suffix only needs separation and size information. All arithmetic
hypotheses on the old weight follow from the actual construction. -/
theorem Ready.setting (a : Ready N Q ε) (s : Bins.Supply Q)
    (hp : cutoff Q ^ 6 ≤ P) (hX : (P:ℝ) ≤ X Q (n Q))
    (hw : Sample.SeedWeights A U V δ Q) (b : Label (slots s))
    {M : ℕ} [NeZero M] (hM : (2*P).factorial ∣ M) (j : J → Bin)
    (hs : Fixed.Separate j) (hlo : ∀ c, P ≤ Fixed.d j c)
    (hhi : ∀ c, Fixed.d j c ≤ 3 * P)
    (hl : ∀ p ∈ Fixed.S j, 3 * cutoff Q < p) (hu : ∀ p ∈ Fixed.S j, p < P)
    (hcap : Fixed.cap j ≤ R₀) (hr : 1 + 16 * log P ≤ R₀)
    (hξ : 1 / (cutoff Q : ℝ) ≤ ξ) :
    Rows.Setting M P ((scale a.large s hp).H b) (3*cutoff Q).factorial j
      (((scale a.large s hp).family (ofWeights hw)).W b)
      (B Q (V / Divisors.mass A) (h Q)) R₀ ξ := by
  let G := scale a.large s hp
  have hc := a.comparison _ _ hw.capLo hw.capHi hp hX
  have ht := G.top
  have hb := G.length b
  have hk := hc.length
  have hK : (200:ℝ) ≤ cutoff Q := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ cutoff Q := by linarith only [hK]
  have hpk : (cutoff Q : ℝ) ≤ (primes P).card :=
    (le_self_pow₀ hk1 (show (4:ℕ) ≠ 0 by decide)).trans
      ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 4)).trans hc.band_card)
  have hpr : (0:ℝ) < (primes P).card := (zero_lt_one.trans_le hk1).trans_le hpk
  have hbase : (3*cutoff Q).factorial ∣ M :=
    (Nat.factorial_dvd_factorial (show 3*cutoff Q ≤ 2*P by omega)).trans hM
  have hcop (p) (h : p ∈ Fixed.S j) : (3*cutoff Q).factorial.Coprime p :=
    ((Fixed.prime j h).coprime_factorial_of_lt (hl p h)).symm
  refine ⟨?_, ?_, hs, card_pos.mp (Nat.cast_pos.mp hpr),
    (one_div_le_one_div_of_le (zero_lt_one.trans_le hk1) hpk).trans hξ, ?_, hcap, hlo, hhi,
    ?_, hu, hbase, ?_, ?_, hcop, ?_, G.W_period _ b, (G.family _).W_nonneg b,
    scale_bound a.large s hp hw b, G.W_mean_le _ hbase b, ?_, fun p h => G.W_prime _ h b⟩
  · have hq := a.large.hQ
    rw [(scale_lengths a.large s hp b).2]
    exact (by nlinarith only [hq] : 8 ≤ Q^2).trans
      (Nat.le_mul_of_pos_right _ (Block.step_pos _))
  · change G.H b < P
    omega
  · refine le_trans (add_le_add le_rfl ?_) hr
    rw [div_le_iff₀ hpr]
    linarith only [Sieve.prime_count hc.large_band]
  · intro p h
    exact hb.trans_lt ((show cutoff Q ≤ 3 * cutoff Q by omega).trans_lt (hl p h))
  · exact hs.q_dvd fun p h =>
      (Nat.dvd_factorial (Fixed.prime j h).pos (show p ≤ 2*P from by have := hu p h; omega)).trans hM
  · exact fun p h =>
      (Nat.dvd_factorial (mem_primes.mp h).2.pos (mem_primes.mp h).1.2.le).trans hM
  · exact fun p h => ((mem_primes.mp h).2.coprime_factorial_of_lt
      (ht.trans_le (mem_primes.mp h).1.1)).symm
  · intro c
    exact G.W_mul _ (Nat.Coprime.prod_right fun i _ =>
      hcop _ (mem_biUnion.mpr ⟨i, mem_univ i, (c i).property⟩)) b

end Scheduled

end Chowla.Prefix
