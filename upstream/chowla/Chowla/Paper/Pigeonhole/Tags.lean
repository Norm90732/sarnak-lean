module

public import Chowla.Paper.Pigeonhole.Strip
import Mathlib.Tactic.Positivity

/-! # Two matching dense strips at an integer ratio

Choose one occupied mesh cell at each of M+1 successive dilates.
The first pigeonhole fixes the same cell at two dilates. The second
pigeonhole will preserve both dilates and that cell on many dyadic scales.
-/

@[expose] public section
noncomputable section
open Filter Finset

namespace Chowla.Paper.Pigeonhole

/-- A tag t=(u,B) specifies bases 2^k u and 2^k u B. -/
def Match (ξ : ℝ) (t : ℕ × ℕ) (k : ℕ) : Prop :=
  Good ξ (2^k*t.1) ∧ Good ξ (2^k*t.1*t.2)

private lemma repeat_cell {M : ℕ} (c : Fin (M+1) → Fin M) :
    ∃ r s : Fin (M+1), r.val < s.val ∧ c r = c s := by
  have hh : ¬ Function.Injective c := by
    intro h
    have ht := Fintype.card_le_of_injective c h
    simp at ht
  unfold Function.Injective at hh
  push Not at hh
  obtain ⟨r,s,h,hne⟩ := hh
  have h' : r.val ≠ s.val := fun he => hne (Fin.ext he)
  rcases lt_or_gt_of_ne h' with h'|h'
  · exact ⟨r,s,h',h⟩
  · exact ⟨s,r,h',h.symm⟩

theorem tags {ξ : ℝ} (hξ : 0 < ξ) (hu : ξ ≤ 1/2) {D : ℕ} (hD : 2 ≤ D) :
    ∃ F : Finset (ℕ × ℕ), (∀ t ∈ F, 0 < t.1 ∧ D ≤ t.2) ∧
      ∀ᶠ k : ℕ in atTop, ∃ t ∈ F, Match ξ t k := by
  obtain ⟨M,hm⟩ := mesh hξ hu
  have hm2 := hm.two
  let U := ((range M) ×ˢ ((range (M+1)) ×ˢ (range (M+1)))).filter
    (fun v => v.2.1 < v.2.2)
  let T (v : ℕ × ℕ × ℕ) := (D^v.2.1 * (M+v.1), D^(v.2.2-v.2.1))
  refine ⟨U.image T, ?_, ?_⟩
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have hr := (mem_filter.mp hv).2
    exact ⟨Nat.mul_pos (pow_pos (by omega) _) (by omega),
      le_self_pow₀ (by omega : 1 ≤ D) (Nat.sub_pos_of_lt hr).ne'⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp Sieve.eventually_prime_count
  have ht : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [ht.eventually_ge_atTop N,ht.eventually_ge_atTop 2] with k hk hk'
  have hsel (r : Fin (M+1)) :
      ∃ i : Fin M, Good ξ ((2^k*D^r.val)*(M+i.val)) := by
    have hlo : 2^k ≤ 2^k*D^r.val := Nat.le_mul_of_pos_right _ (by positivity)
    exact strip_somewhere hm hξ (hk'.trans hlo)
      (hN _ ((hk.trans hlo).trans (Nat.le_mul_of_pos_right _ (by omega))))
  choose c hc using hsel
  obtain ⟨r,s,hrs,he⟩ := repeat_cell c
  let v := ((c r).val,r.val,s.val)
  have hv : v ∈ U := mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (c r).isLt,
    mem_product.mpr ⟨mem_range.mpr r.isLt,mem_range.mpr s.isLt⟩⟩,hrs⟩
  refine ⟨T v,mem_image_of_mem T hv,?_,?_⟩
  · change Good ξ (2^k*(D^r.val * (M+(c r).val)))
    rw [← mul_assoc]
    exact hc r
  · change Good ξ (2^k*(D^r.val * (M+(c r).val))*D^(s.val-r.val))
    rw [he,mul_assoc,mul_right_comm (D^r.val),← pow_add,Nat.add_sub_of_le hrs.le,
      ← mul_assoc]
    exact hc s

end Chowla.Paper.Pigeonhole
