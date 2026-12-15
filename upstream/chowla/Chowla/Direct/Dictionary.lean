module

public import Chowla.Direct.Codes
public import Chowla.Direct.Observable
public import Chowla.Direct.Waves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A dictionary for interval cuts with arbitrary unit phases -/

@[expose] public section
set_option autoImplicit false
open Finset Real
open Chowla.Levels Chowla.Raise
open scoped Classical

namespace Chowla.Direct

private theorem log_card_dictionary {n m h : ℕ} (hn : 0 < n) (hm : 0 < m)
    {η C : ℝ} (hh : 2 ≤ h) (hη : 0 < η) (hη1 : η ≤ 1) (hC : 0 < C)
    (hn' : log n ≤ C * size h (η / 2)) (hm' : (m : ℝ) ≤ 9 / η) :
    log ((n : ℝ) * (m * m * ((h + 1 : ℝ) * (h + 1)))) ≤
      (3 * C + 26) * size h η := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hh0 : (0 : ℝ) < h := zero_lt_one.trans_le hh1
  have hr := one_le_size hh hη hη1
  have he := log_nonneg ((le_div_iff₀ hη).mpr (by simpa using hη1) : 1 ≤ 1 / η)
  have hl := log_nonneg hh1
  have h2 : log 2 ≤ 2 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans (by norm_num)
  have h9 : log 9 ≤ 9 := (log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)).trans (by norm_num)
  have hu : size h (η / 2) ≤ 3 * size h η := by
    unfold size
    rw [show 1 / (η / 2) = 2 * (1 / η) by ring,
      log_mul (by norm_num : (2 : ℝ) ≠ 0) (by positivity)]
    linarith
  have hv : log m ≤ 10 * size h η := by
    refine (log_le_log hm0 hm').trans ?_
    unfold size
    rw [show 9 / η = 9 * (1 / η) by ring, log_mul (by norm_num) (by positivity)]
    linarith
  have ht : log ((h : ℝ) + 1) ≤ 3 * size h η := by
    refine (log_le_log (by positivity) (by linarith : (h : ℝ) + 1 ≤ 2 * h)).trans ?_
    rw [log_mul (by norm_num) hh0.ne']
    unfold size
    linarith
  rw [log_mul hn0.ne' (by positivity), log_mul (by positivity) (by positivity),
    log_mul hm0.ne' hm0.ne', log_mul (by positivity) (by positivity)]
  linarith only [hn', hv, ht, mul_le_mul_of_nonneg_left hu hC.le]

variable {X : Type*} {v : X → ℤ → ℂ} {A : Wave.Source}

/-- Record an uncut orbit, a unit phase, and two cut endpoints. -/
private theorem piece_parameters (hA : A.tests = Set.range v) (h : ℕ)
    (a : A.system.atoms) :
    ∃ x : X, ∃ z : {z : ℂ // ‖z‖ ≤ 1}, ∃ l r : Fin (h + 1),
      ∀ t : ℕ, t < h → a.val t = if l.val ≤ t ∧ t < r.val then z.val * v x t else 0 := by
  obtain ⟨a, U, ⟨u,hu,z,hz,I,hI,he⟩, rfl⟩ := a
  rw [hA] at hu
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨l,r,hlr,hr,hmem⟩ := cut_on_window h I hI
  refine ⟨x, ⟨z,hz.le⟩, ⟨l,by omega⟩, ⟨r,by omega⟩, ?_⟩
  intro t ht
  change U (t : ℤ) = if l ≤ t ∧ t < r then z * v x t else 0
  rw [he, hmem t (mem_Ico.mpr (by omega))]
  simp

private theorem mul_error {a b x y : ℂ} {η : ℝ}
    (ha : ‖a‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hab : ‖a - b‖ ≤ η / 2) (hxy : ‖x - y‖ ≤ η / 2) :
    ‖a * x - b * y‖ ≤ η := by
  rw [show a * x - b * y = a * (x-y) + (a-b) * y by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  linarith [mul_le_of_le_one_left (norm_nonneg (x-y)) ha,
    mul_le_of_le_one_right (norm_nonneg (a-b)) hy]

/-- A logarithmic bound for the orbit labels gives a logarithmic
dictionary of genuine atoms with all the cuts and phases allowed. -/
theorem LogCodes.atomNet (hc : LogCodes v) (hA : A.tests = Set.range v) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      AtomNet A.system h η (C * size h η) := by
  obtain ⟨C,hC,hcode⟩ := hc
  refine ⟨3 * C + 26, by positivity, ?_⟩
  intro h hh η hη hη1
  choose x z l r hx using piece_parameters hA h
  obtain ⟨n,hn,label,hlabel⟩ := hcode h hh (η/2) (by positivity) (by linarith)
  obtain ⟨m,hm,hm',phase,hphase⟩ := disk_labels hη hη1
  let Y := Fin n × (Fin m × Fin m) × (Fin (h+1) × Fin (h+1))
  let tag (a : A.system.atoms) : Y := (label (x a), phase (z a), l a, r a)
  obtain ⟨S,hS,hrep⟩ := finite_representatives tag
  let D := S.image (@Subtype.val _ A.system.atoms)
  let a₀ : A.system.atoms := ⟨0, A.system.zero⟩
  have hD : D.Nonempty := by
    obtain ⟨b,hb,_⟩ := hrep a₀
    exact ⟨b.val, mem_image_of_mem _ hb⟩
  refine ⟨D,hD,?_,?_,?_⟩
  · have hcard : D.card ≤ Fintype.card Y := card_image_le.trans hS
    have hn0 := (label (x a₀)).isLt
    have hlog := log_card_dictionary (by omega : 0 < n) hm hh hη hη1 hC hn hm'
    have hD0 : (0 : ℝ) < D.card := by exact_mod_cast card_pos.mpr hD
    exact (log_le_log hD0 (Nat.cast_le.mpr hcard)).trans (by simpa [Y] using hlog)
  · rintro _ hd
    obtain ⟨a,_,rfl⟩ := mem_image.mp hd
    exact a.property
  · intro a ha
    let a' : A.system.atoms := ⟨a,ha⟩
    obtain ⟨b,hb,he⟩ := hrep a'
    refine ⟨b.val, mem_image_of_mem _ hb, fun t ht => ?_⟩
    obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    obtain ⟨he₃,he₄⟩ := Prod.mk.inj he₂
    obtain ⟨he₅,he₆⟩ := Prod.mk.inj he₄
    change ‖b.val t - a'.val t‖ ≤ η
    rw [hx b t ht, hx a' t ht, he₅, he₆]
    split
    · have hu : v (x a') ∈ A.tests := hA.symm ▸ Set.mem_range_self _
      exact mul_error (z b).property (A.bound hu _) (hphase _ _ he₃) (hlabel _ _ he₁ t ht)
    · simpa using hη.le

end Chowla.Direct
