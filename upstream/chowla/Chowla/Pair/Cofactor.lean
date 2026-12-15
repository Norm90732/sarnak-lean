module

public import Chowla.Pair.Slice
public import Chowla.MarkedGraph.Window
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped ComplexConjugate BigOperators
open MarkedGraph Real

/-- A cutoff test with one periodic multiplier.  This part of the
comparison does not need information about nilmanifolds. -/
def Cutoff (h : ℕ) (r : ℝ) (u : ℕ) (f A : ℕ → ℂ) : Prop :=
  ∃ l t m : ℕ, u ≤ l ∧ l ≤ t ∧ t ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp r ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l t then ψ n * A n else 0

/-- Dilate the two endpoints, pass to their intersection, and strip
the two multipliers at once. Both physical origins stay in their blocks. -/
theorem cofactor {h u v p q N : ℕ} {Q r w : ℝ}
    {f g A D : ℕ → ℂ} (hf : Cutoff h r u f A) (hg : Cutoff h r v g D)
    (hQ : 0 < Q) (hq : Q ≤ q) (hH : 1 ≤ width h Q)
    (hw : 0 < w) (he : w ≤ ‖overlap N f g p q‖) :
    ∃ b m n : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
      0 < m ∧ (m:ℝ) ≤ exp (2*r) ∧ 0 < n ∧ (n:ℝ) ≤ 2 * width h Q ∧
      w ≤ m * ‖∑ i ∈ range n, pair A D p q (b+m*i)‖ := by
  obtain ⟨l,t,k,hl,_,ht,hk,hk',ψ,hψ,hψ',hψf⟩ := hf
  obtain ⟨l',t',k',hl',_,ht',hK,hK',φ,hφ,hφ',hφg⟩ := hg
  let keep := fun a : ℕ => q*a ∈ Ico l t ∧ p*a ∈ Ico l' t'
  let S := (range N).filter keep
  let m := k*k'
  let χ := fun a : ℕ => ψ (q*a) * conj (φ (p*a))
  have hχ : Function.Periodic χ m := by
    intro a
    have h₁ := hψ.nat_mul (q*k') (q*a)
    have h₂ := hφ.nat_mul (p*k) (p*a)
    rw [Nat.cast_id, show q*k'*k = q*m by unfold m; ring] at h₁
    rw [Nat.cast_id, show p*k*k' = p*m by unfold m; ring] at h₂
    unfold χ
    rw [Nat.mul_add,Nat.mul_add,h₁,h₂]
  have hχ' (a : ℕ) : ‖χ a‖ ≤ 1 := by
    unfold χ
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' _)).trans (hφ' _)
  have hS (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (c : ℕ)
      (hac : a ≤ c) (hcb : c ≤ b) : c ∈ S := by
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb,hb₁,hb₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (hcb.trans_lt (mem_range.mp hb)),
      mem_Ico.mpr ⟨(mem_Ico.mp ha₁).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₁).2⟩,
      mem_Ico.mpr ⟨(mem_Ico.mp ha₂).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₂).2⟩⟩
  have hsum : overlap N f g p q = ∑ i ∈ S, χ i * pair A D p q i := by
    unfold S overlap
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h₁ : q*a ∈ Ico l t <;> by_cases h₂ : p*a ∈ Ico l' t' <;>
      simp [pair,hψf,hφg,h₁,h₂,χ]
    ring
  rw [hsum] at he
  have hm : 0 < m := Nat.mul_pos hk hK
  obtain ⟨b,n,hb,hn,hc,hs⟩ := strip hm hS hχ hχ' hw he
  have hbq := mem_Ico.mp (mem_filter.mp hb).2.1
  have hbp := mem_Ico.mp (mem_filter.mp hb).2.2
  refine ⟨b,m,n,hl.trans hbq.1,hbq.2.trans_le ht,hl'.trans hbp.1,hbp.2.trans_le ht',
    hm,?_,hn,?_,hs⟩
  · rw [show m = k*k' from rfl,Nat.cast_mul,two_mul,exp_add]
    exact mul_le_mul hk' hK' (Nat.cast_nonneg _) (exp_pos _).le
  · have hcq := (mem_Ico.mp (mem_filter.mp hc).2.1).2.trans_le ht
    have hi : q * (n-1) ≤ h := by
      have h₁ := hl.trans hbq.1
      have h₂ := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left (n-1) hm)
      rw [Nat.mul_add] at hcq
      omega
    have hz : ((n-1:ℕ):ℝ) ≤ width h Q := by
      apply (le_div_iff₀ hQ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast hi)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hz
    linarith

/-- Conversion from raw edge weight to a bias on a sufficiently long
progression. The logarithmic losses include both periods. -/
theorem density {n m : ℕ} {r R H δ : ℝ} (hr : 1 ≤ r) (hR : 4*r ≤ R)
    (hδ : exp (-r) ≤ δ) (hH : 0 < H) (hm : (m:ℝ) ≤ exp (2*r))
    (hn : 0 < n) (hu : (n:ℝ) ≤ 2*H) {F : ℕ → ℂ} (hF : ∀ i, ‖F i‖ ≤ 1)
    (hh : δ * H ≤ m * ‖∑ i ∈ range n, F i‖) :
    (m:ℝ) ≤ exp R ∧ exp (-R)*H ≤ n ∧ (n:ℝ) ≤ exp R*H ∧
    exp (-R) ≤ ‖𝔼 i ∈ range n, F i‖ := by
  have h₂ : 2 ≤ exp r := by linarith [add_one_le_exp r]
  have h₃ : exp (-3*r)*H ≤ ‖∑ i ∈ range n, F i‖ := by
    apply le_of_mul_le_mul_left _ (exp_pos (2*r))
    rw [← mul_assoc,← exp_add,show 2*r + -3*r = -r by ring]
    exact (mul_le_mul_of_nonneg_right hδ hH.le).trans
      (hh.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  refine ⟨hm.trans (exp_le_exp.mpr (by linarith)), ?_,
    hu.trans (mul_le_mul_of_nonneg_right (h₂.trans (exp_le_exp.mpr (by linarith))) hH.le),?_⟩
  · calc
      _ ≤ exp (-3*r)*H := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le
      _ ≤ ‖∑ i ∈ range n, F i‖ := h₃
      _ ≤ ∑ i ∈ range n, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum (fun i _ => hF i)
      _ = _ := by simp
  · rw [expect_eq_sum_div_card,norm_div,card_range,Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ exp (-R)*(exp r*H) := mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_right h₂ hH.le)) (exp_pos _).le
      _ = exp (-R+r)*H := by rw [← mul_assoc,← exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le).trans h₃

end Chowla.Pair
