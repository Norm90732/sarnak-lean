module

public import Chowla.Paper.RealCutoffs
public import Chowla.Paper.Signed
public import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Relative natural densities of prescribed Liouville signs

The shifts and the residue class may be signed integers. The denominator
counts the actual positive starts in the chosen class up to the real cutoff.
The main input is ordinary Chowla. The proof also covers the empty pattern.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Finset ArithmeticFunction
open scoped Topology
namespace Chowla
namespace Paper

/-- Positive starts in a fixed congruence class, with the endpoint included. -/
def progression (a d : ℤ) (N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun n : ℕ => (n:ℤ) ≡ a [ZMOD d]

private theorem lower {a d : ℤ} (hd : 0 < d) {N : ℕ} (hN : d.toNat ≤ N) :
    N ≤ 2 * d.toNat * (progression a d N).card := by
  let D := d.toNat
  let b := ((a-1)%d).toNat
  have hD : (D:ℤ) = d := Int.toNat_of_nonneg hd.le
  have hD' : 0 < D := by omega
  have hb : (b:ℤ) = (a-1)%d := Int.toNat_of_nonneg (Int.emod_nonneg _ hd.ne')
  have hb' : b < D := by have := Int.emod_lt_of_pos (a-1) hd; omega
  have hn : N / D ≤ (progression a d N).card := by
    rw [← card_range (N/D)]
    apply card_le_card_of_injOn (fun i => i*D + (b+1))
    · intro i hi
      have hm := Nat.mul_le_mul_right D (show i+1 ≤ N/D from mem_range.mp hi)
      rw [Nat.succ_mul] at hm
      have hl := Nat.div_mul_le_self N D
      change i*D + (b+1) ∈ progression a d N
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(Nat.succ_pos b).trans_le (Nat.le_add_left _ _),
        (Nat.add_le_add_left hb' _).trans (hm.trans hl)⟩,?_⟩
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,hD,hb]
      apply Int.modEq_iff_dvd.mpr
      refine ⟨(a-1)/d-i,?_⟩
      rw [Int.emod_def]
      ring
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_right hD' (Nat.add_right_cancel he)
  have h1 := Nat.div_add_mod N D
  have h2 : D ≤ D*(N/D) := Nat.le_mul_of_pos_right D (Nat.div_pos hN hD')
  have h3 := Nat.mod_lt N hD'
  refine le_trans ?_ (Nat.mul_le_mul_left (2*D) hn)
  rw [mul_assoc,two_mul]
  omega

private theorem relative {A B : ℕ → ℝ} {K C : ℝ} (hK : 0 < K) (hC : 0 < C)
    (hB : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ C * B N)
    (h : Tendsto (fun N : ℕ => (K * A N - B N) / (N:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => A N / B N) atTop (𝓝 K⁻¹) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),hB,
    Metric.tendsto_nhds.mp h (ε*K/C) (by positivity)] with N hN hsize he
  have hn : 0 < (N:ℝ) := by positivity
  have hb := pos_of_mul_pos_right (hn.trans_le hsize) hC.le
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hn,div_lt_iff₀ hn] at he
  rw [Real.dist_eq,show A N / B N - K⁻¹ = (K*A N-B N)/(K*B N) by field_simp,
    abs_div,abs_of_pos (mul_pos hK hb),div_lt_iff₀ (mul_pos hK hb)]
  exact he.trans_le ((mul_le_mul_of_nonneg_left hsize (by positivity : 0 ≤ ε*K/C)).trans_eq
    (by field_simp))

end Paper

/-- Relative density among all starts in a prescribed arithmetic progression.
For modulus one, this is the ordinary natural density for signed shifts. -/
theorem ShiftChowla.patterns_progression (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1)
    (a d : ℤ) (hd : 0 < d) :
    Tendsto (fun x : ℝ =>
      let I := Paper.progression a d ⌊x⌋₊
      ((I.filter fun n : ℕ => ∀ i ∈ s, liouville ((n:ℤ)+i).toNat = ε i).card : ℝ) / I.card)
      atTop (𝓝 (((2:ℝ)^s.card)⁻¹)) := by
  let c (n : ℕ) : ℝ := if (n:ℤ) ≡ a [ZMOD d] then 1 else 0
  have hp : Function.Periodic c d.toNat := by
    intro n
    simp only [c,Nat.cast_add,Int.toNat_of_nonneg hd.le,Int.add_modulus_modEq_iff]
  have hd' : 0 < d.toNat := by omega
  have hB : ∀ᶠ N : ℕ in atTop, (N:ℝ) ≤ 2 * d.toNat * (Paper.progression a d N).card := by
    filter_upwards [eventually_ge_atTop d.toNat] with N hN
    exact_mod_cast Paper.lower (a:=a) hd hN
  let A (N : ℕ) : ℝ := ((Paper.progression a d N).filter fun n : ℕ =>
    ∀ i ∈ s, liouville ((n:ℤ)+i).toNat = ε i).card
  refine (Paper.relative (A:=A) (K:=(2:ℝ)^s.card) (by positivity) (by positivity)
    hB ?_).comp (tendsto_nat_floor_atTop (α:=ℝ))
  refine (h.signed_pattern s ε hε c _ hd' hp).congr' (Eventually.of_forall ?_)
  intro N
  unfold mean
  rw [← Paper.sum_starts N (fun n => c n *
    ((if ∀ i ∈ s, liouville ((n:ℤ)+i).toNat = ε i then (2:ℝ)^s.card else 0) - 1))]
  simp only [c,A,Paper.progression,ite_mul,one_mul,zero_mul,← sum_filter,sum_sub_distrib,
    sum_const,nsmul_eq_mul,mul_one,mul_comm ((2:ℝ)^s.card)]

/-- In the full sequence, the count is normalized by the real cutoff itself. -/
theorem ShiftChowla.signed_patterns (h : ShiftChowla) (s : Finset ℤ)
    (ε : ℤ → ℤ) (hε : ∀ i ∈ s, ε i = 1 ∨ ε i = -1) :
    Tendsto (fun x : ℝ =>
      (((Icc 1 ⌊x⌋₊).filter fun n : ℕ => ∀ i ∈ s,
        liouville ((n:ℤ)+i).toNat = ε i).card : ℝ) / x)
      atTop (𝓝 (((2:ℝ)^s.card)⁻¹)) := by
  have hi (N : ℕ) : Paper.progression 0 1 N = Icc 1 N := by
    simp [Paper.progression,Int.ModEq]
  have hlim := (h.patterns_progression s ε hε 0 1 one_pos).mul
    (tendsto_nat_floor_div_atTop (R:=ℝ))
  simp only [hi,Nat.card_Icc,Nat.add_sub_cancel,mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have hn : (⌊x⌋₊:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.floor_pos.mpr hx).ne'
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

end Chowla
