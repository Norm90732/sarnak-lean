module

public import Chowla.Ascent.Output
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! # Row compression for one fixed choice of bins -/

@[expose] public section
noncomputable section
open Finset Chowla.Law Chowla.Entropy
open scoped BigOperators
namespace Chowla.Ascent.Packet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H N D t : ℕ}
  (u : Cut) (w : Weight) (b : ι → Bin) (a : Code H)

theorem compression (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (hwide : ∀ p ∈ Fixed.S b, H ≤ p) (ht : 0 < t) (hN : 0 < N)
    (hsize : ∀ c, N ≤ Fixed.d b c * H)
    {K B ρ θ : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) * H / N ≤ K)
    (hB : 0 < B) (hw : ∀ z, w.W z ≤ B)
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (ha : a.cost ≤ H * ρ / B) :
    ∃ a' : Code N,
      a'.cost ≤ Real.log (2 * ((w.M * Fixed.q b : ℕ):ℝ)) +
        θ * ⌊Fixed.X b⌋₊ * (H * ρ / B) ∧
      ∀ f : Obs, UnitBound f →
        √(err u t f (w.extend hs hc).W a') ≤
          √(input w b a u t hsize f) + 2 * √(((2:ℝ)^Fintype.card ι)⁻¹) +
            √(√(8 * (K * ((2:ℝ)^Fintype.card ι)⁻¹ * ρ * Fixed.cap b / θ))) := by
  classical
  refine extract u t w b a hs hc hsize (by positivity) hθ.le ?_
  have hn : I u t (fun _ _ => (t:ℝ)⁻¹) ≤ 1 := by
    rw [I_const, mul_inv_cancel₀ (by positivity)]
  have hm : I u t (fun _ n => (t:ℝ)⁻¹ * ∑ v : Fin N,
      (w.W (n+v) * Fixed.L b (n+v)) / N) ≤ 1 :=
    (w.extend hs hc).block_mass u ht hN
  refine Ordinary.prime_stage (M := fun _ _ => ↥a.book) u t (fun _ _ => (t:ℝ)⁻¹)
    (label w b a) (Fixed.r b) Fin.val (lower w b)
    (messages w b a) (read w b a hsize) B K ρ θ (fun i => (b i).cap)
    (fun i => (b i).prime) (fun i t => hwide _ (mem_biUnion.mpr
      ⟨i, mem_univ _, t.property⟩)) (fun _ => Subtype.val_injective)
    hs.sep hN hsize hk (bdd_const _) (fun _ _ => by positivity) hn hB
    (fun _ _ => w.nonneg _) (fun _ _ => hw _) (fun i => (b i).U_le)
    ?_ hρ hθ ?_ (read_bound w b a hsize)
  · refine le_trans (le_of_eq (I_congr u t (fun X n _ _ => ?_))) hm
    exact congrArg (_ * ·) (sum_congr rfl (fun v _ => congrArg (· / (N:ℝ))
      (upper_at w b a X n v)))
  · intro z c
    rw [Fintype.card_coe]
    exact a.card_le_exp.trans (Real.exp_le_exp.mpr ha)

theorem input_le (hs : Fixed.Separate b) (hc : (Fixed.q b).Coprime w.M)
    (ht : 0 < t) (hH : 0 < H) (hD : 0 < D)
    (hsize : ∀ c, D*H ≤ Fixed.d b c * H)
    (hDd : ∀ c, D ≤ Fixed.d b c)
    {K : ℝ} (hk : ∀ c, (Fixed.d b c:ℝ) ≤ K * D)
    {f : Obs} (hf : UnitBound f) :
    input w b a u (D*t) hsize f ≤
      K^2 * (𝔼 c, err u t (pull (Fixed.d b c) f)
        (fun n => w.W n * Fixed.U b c n) a) := by
  rw [input_eq w b a u (D*t) hsize hf, mul_expect]
  refine expect_le_expect fun c _ => norm_rowLoss u ht hH hD (Fixed.d_pos b c)
    (hDd c) (hsize c) (hk c) (fun z => mul_nonneg (w.nonneg _) (Fixed.U_nonneg b c z))
    (w.row_bdd b c) (w.row_invariant hs hc c) a hf

end Chowla.Ascent.Packet
