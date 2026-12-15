module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Covering a polynomially sensitive family of sequences

A bounded finite array of real parameters can be rounded simultaneously.
Polynomial growth of the coordinate sensitivity up to time h then costs
only logarithmically many bits in h and the target accuracy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped Classical

namespace Chowla.OrbitNet

variable {X ι : Type*} [Fintype ι] {M δ : ℝ}

omit [Fintype ι] in
private theorem scalar_labels (hδ : 0 < δ)
    (f : X → ℝ) (hf : ∀ x, |f x| ≤ M) :
    ∃ code : X → Fin (⌊2*M/δ⌋₊+1), ∀ x y, code x = code y → |f x - f y| ≤ δ := by
  let r (x : X) := (f x + M) / δ
  have hr (x : X) : 0 ≤ r x := div_nonneg (by linarith [(abs_le.mp (hf x)).1]) hδ.le
  have hu (x : X) : r x ≤ 2*M/δ := by
    refine div_le_div_of_nonneg_right ?_ hδ.le
    linarith [(abs_le.mp (hf x)).2]
  let c (x : X) : Fin (⌊2*M/δ⌋₊+1) := ⟨⌊r x⌋₊, Nat.lt_succ_of_le (Nat.floor_mono (hu x))⟩
  have hd (x y : X) (h : c x = c y) : f x - f y ≤ δ := by
    have he : ⌊r x⌋₊ = ⌊r y⌋₊ := congrArg Fin.val h
    have hh := Nat.lt_floor_add_one (r x)
    rw [he] at hh
    have ht : r x - r y ≤ 1 := by linarith [Nat.floor_le (hr y)]
    rw [show r x - r y = (f x - f y)/δ by unfold r; rw [← sub_div]; ring,
      div_le_one hδ] at ht
    exact ht
  exact ⟨c,fun x y h => abs_le.mpr ⟨by linarith [hd y x h.symm], hd x y h⟩⟩

theorem array_labels (hM : 0 < M) (hδ : 0 < δ)
    (f : X → ι → ℝ) (hf : ∀ x i, |f x i| ≤ M) :
    ∃ n : ℕ, log n ≤ Fintype.card ι * log (2*M/δ+1) ∧
      ∃ code : X → Fin n, ∀ x y, code x = code y → ∀ i, |f x i - f y i| ≤ δ := by
  choose c hc using fun i => scalar_labels hδ (fun x => f x i) (fun x => hf x i)
  let N := ⌊2*M/δ⌋₊+1
  let tag (x : X) : ι → Fin N := fun i => c i x
  refine ⟨Fintype.card (ι → Fin N),?_,(Fintype.equivFin _) ∘ tag,?_⟩
  · have hn : 0 < N := Nat.succ_pos _
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply log_le_log (by positivity)
    unfold N
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  · intro x y h i
    have ht : tag x = tag y := (Fintype.equivFin _).injective h
    exact hc i x y (congrFun ht i)

/-- Parameter differences at scale δ permit an error A h^k δ in each
of the first h observations. -/
theorem polynomial_labels (v : X → ℤ → ℂ) (f : X → ι → ℝ)
    (hM : 0 < M) (hf : ∀ x i, |f x i| ≤ M) {A : ℝ} (hA : 1 ≤ A) (k : ℕ)
    (hs : ∀ (h : ℕ), 2 ≤ h → ∀ δ : ℝ, 0 < δ → ∀ x y,
      (∀ i, |f x i - f y i| ≤ δ) →
      ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ A * (h:ℝ)^k * δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 2 ≤ h → ∀ η : ℝ, 0 < η → η ≤ 1 →
      ∃ n : ℕ, log n ≤ C * (1 + log h + log (1/η)) ∧
        ∃ code : X → Fin n, ∀ x y, code x = code y →
          ∀ t : ℕ, t < h → ‖v x t - v y t‖ ≤ η := by
  let B := 2*M*A+1
  have ha := zero_lt_one.trans_le hA
  have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hbl := log_nonneg hb
  let d := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d*(log B + k + 1)+1,by positivity,?_⟩
  intro h hh η hη hη1
  have h1 : 1 ≤ (h : ℝ) := by exact_mod_cast (by omega : 1 ≤ h)
  have hh' := zero_lt_one.trans_le h1
  have hh1 : 1 ≤ 1/η := (one_le_div hη).mpr hη1
  let δ := η/(A*h^k)
  have hδ : 0 < δ := by unfold δ; positivity
  have ht : 2*M/δ+1 ≤ B*h^k*(1/η) := by
    calc
      _ ≤ 2*M/δ + (h:ℝ)^k*(1/η) := add_le_add le_rfl
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) hh1)
      _ = _ := by unfold B δ; field_simp
  obtain ⟨n,hn,c,hc⟩ := array_labels hM hδ f hf
  refine ⟨n,hn.trans ?_,c,?_⟩
  · refine (mul_le_mul_of_nonneg_left (log_le_log (by positivity) ht) hd).trans ?_
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow]
    have hhl := log_nonneg h1
    have hηl := log_nonneg hh1
    have he : log B + (k:ℝ) * log h + log (1/η) ≤
        (log B + k + 1) * (1 + log h + log (1/η)) := by
      nlinarith [mul_nonneg hbl hhl, mul_nonneg hbl hηl,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hηl]
    exact (mul_le_mul_of_nonneg_left he hd).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity))
  · intro x y he t ht'
    refine (hs _ hh δ hδ x y (hc _ _ he) t ht').trans_eq ?_
    exact mul_div_cancel₀ η (by positivity)

end Chowla.OrbitNet
