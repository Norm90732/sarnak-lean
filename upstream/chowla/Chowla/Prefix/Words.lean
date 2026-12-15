module

public import Chowla.Prefix.Selection
public import Chowla.Rows.Normalized
public import Chowla.Combine.RecordSize
public import Chowla.Bins.Last
public import Chowla.Sample.Fitting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Reusing the actual block dictionaries in the row decoder

The row alphabet is the upper word and one residue. Both words used
in fitting are drawn from the original dictionaries. The final upper
window is shortened by monotonicity of the unnormalized error.
-/

@[expose] public section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen)
namespace Row

variable {H T P K M m F : ℕ} {cut : Cut} {Y : Obs}
    {B₀ R δ D t τ : ℝ} {W : ℕ → ℝ}
    {J : Type} [Fintype J] [DecidableEq J] {j : J → Bin}

abbrev Letter (a : Ascent.Code H) := ↥a.book

theorem card (a : Ascent.Code H) : Fintype.card (Letter a) = a.book.card :=
  Fintype.card_coe _

def pick (a : Ascent.Code H) (X n : ℕ) : Letter a := ⟨_, a.mem X n⟩

def unpack (a : Ascent.Code H) (z : Letter a) : Fin H → ℝ := z.val

theorem one (a : Ascent.Code H) (z : Letter a) (i : Fin H) : |unpack a z i| ≤ 1 :=
  a.bound _ z.property _

theorem shorten {l v : ℕ} (h : l ≤ v) (a : Ascent.Code H)
    (hy : UnitBound Y) (hw : Bdd fun _ n => W n) (hn : ∀ n, 0 ≤ W n) :
    Rows.err cut l W a.read (Rows.view H Y) ≤ v * Ascent.err cut v Y W a := by
  rw [← Rows.ascent_err cut v a hy hw]
  exact I_prefix cut h
    (Rows.bdd_distance hw (show Rows.One a.read from a.abs_le) (Rows.one_view hy H))
    (fun X n => Rows.distance_nonneg hn n _ _)

/-- The right-hand side of the normalized estimate for one row. -/
def price (cut : Cut) (T P : ℕ) (j : J → Bin) (W : ℕ → ℝ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H)) (δ : ℝ) (Y : Obs) : ℝ :=
  250000 *
    (128 * Ascent.err cut (128*T) Y (Rows.lowerW j W P) a +
     128 * Ascent.err cut (128*(P*T)) Y (Rows.upperW j W) z + δ)

theorem bound [NeZero M]
    (s : Rows.Setting M P H m j W B₀ R δ)
    (a : Ascent.Code H) (z : Ascent.Code (P*H))
    (hT : 0 < T) (hy : Fit cut F Y τ)
    (hr : Rows.Rate B₀ R δ D t)
    (hcost : log ((a.book.card*a.book.card:ℕ):ℝ) + 18 ≤ t * H * δ)
    (hl : 3*P*(T*128) ≤ F) (hc : Rows.maxWeight P B₀ R * τ ≤ δ)
    [Nonempty (Letter a)] :
    Combine.before cut T P H W (s.record (pick z)) (s.decode (unpack a) (unpack z)) Y ≤
      price cut T P j W a z δ Y := by
  have hcost' : log (Fintype.card (Letter a × Letter a)) + 18 ≤ t * H * δ := by
    rw [Fintype.card_prod, card]
    exact hcost
  have hp := s.P_pos
  refine (s.before_rate (one a) (one z) (pick a) (pick z) hT hy hr hcost' hl hc).trans ?_
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) le_rfl) (by norm_num)
  · change Rows.err cut (T*128) (Rows.lowerW j W P) a.read (Rows.view H Y) / T ≤ _
    rw [Nat.mul_comm T 128, Rows.ascent_err cut _ a hy.bound s.lower_bdd, Nat.cast_mul]
    push_cast
    field_simp
    exact le_rfl
  · have hlen : T*P*32 ≤ 128*(P*T) := by
      rw [Nat.mul_comm P T, Nat.mul_comm 128]
      exact Nat.mul_le_mul_left _ (by decide)
    refine (div_le_div_of_nonneg_right
      (shorten (cut := cut) hlen z hy.bound s.upper_bdd s.upper_nonneg)
      (by positivity : 0 ≤ (T:ℝ)*P)).trans ?_
    push_cast
    field_simp
    exact le_rfl

omit [DecidableEq J] in
theorem size (z : Ascent.Code (P*H)) (hK : 200 ≤ K)
    (g : Bins.SeparatedBand K P j) (hlog : log P ≤ K)
    (hcost : (K:ℝ)^6 * log z.book.card ≤ P) (hs : Fixed.Separate j) :
    (K:ℝ)^5 * log (Fintype.card (Rows.Alphabet (Letter z) (3*K).factorial j)) ≤ P := by
  unfold Rows.Alphabet
  rw [Fintype.card_prod, card, Fintype.card_fin]
  exact Combine.record_size hK g.large hlog z.card_pos hcost
    (Nat.factorial_pos _) le_rfl hs g.record

end Row

end Chowla.Prefix
