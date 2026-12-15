module

public import Chowla.Raising.Frame
public import Chowla.Raising.Hull

/-! # Coordinates of the complete cells and placement of aligned words -/

@[expose] public section
noncomputable section
open Finset Function

namespace Chowla.Raise.Stage
open Levels Levels.Harmonic

variable (S : Stage) {r : ℝ}

def block (x : S.Sample r) : ℕ := x.1.val * S.Q + x.2.val

def start (x : S.Sample r) : ℕ := S.block x * S.N + 1

def point (x : S.Sample r) (v : Fin S.N) : ℕ := S.start x + v.val

def coord (z : S.Sample r × Fin S.N) : ℕ := S.point z.1 z.2

def Covered (r : ℝ) (a : Word) : Prop :=
  ∀ n, a n ≠ 0 → ∃ z : S.Sample r × Fin S.N, S.coord z = n

/-- Place the sample's local words on their aligned blocks, zero elsewhere. -/
def assemble (u : S.Sample r → Word) : Word :=
  Function.extend S.coord (fun z : S.Sample r × Fin S.N => u z.1 z.2.val) 0

variable {S}

private lemma digits {i j u v d : ℕ} (hu : u < d) (hv : v < d)
    (he : i*d+u = j*d+v) : i = j ∧ u = v := by
  have h : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
    · exact h
    · have := Nat.mul_le_mul_right d (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this
      omega
  subst j
  exact ⟨rfl, Nat.add_left_cancel he⟩

lemma block_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun x : S.Sample r => S.block x) := by
  intro x y he
  obtain ⟨h₁,h₂⟩ := digits (i := x.1.val) (j := y.1.val) x.2.isLt y.2.isLt he
  exact Prod.ext (Subtype.ext h₁) (Fin.ext h₂)

lemma coord_injective (S : Stage) (r : ℝ) :
    Function.Injective (fun z : S.Sample r × Fin S.N => S.coord z) := by
  intro x y he
  change S.block x.1 * S.N + 1 + x.2.val = S.block y.1 * S.N + 1 + y.2.val at he
  obtain ⟨h₁,h₂⟩ := digits (i := S.block x.1) (j := S.block y.1) x.2.isLt y.2.isLt (by omega)
  exact Prod.ext (S.block_injective r h₁) (Fin.ext h₂)

lemma point_bounds (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    S.block x * S.N < S.point x v ∧ S.point x v ≤ S.block x * S.N + S.N := by
  unfold point start
  omega

private lemma cell_interval {i d N u v : ℕ} (hu : u < d) (hv : v < N) :
    i*(d*N) < (i*d+u)*N+1+v ∧ (i*d+u)*N+1+v ≤ i*(d*N)+d*N := by
  have h := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hu)
  rw [Nat.succ_mul] at h
  rw [← Nat.mul_assoc, Nat.add_mul]
  omega

lemma cell_interval_point (S : Stage) (x : S.Sample r) (v : Fin S.N) :
    x.1.val * S.span < S.point x v ∧ S.point x v ≤ x.1.val * S.span + S.span :=
  cell_interval x.2.isLt v.isLt

lemma assemble_point (u : S.Sample r → Word) (x : S.Sample r) (v : Fin S.N) :
    S.assemble u (S.point x v) = u x v.val :=
  (S.coord_injective r).extend_apply (fun z => u z.1 z.2.val) 0 (x,v)

lemma assemble_covered (u : S.Sample r → Word) : S.Covered r (S.assemble u) := by
  intro n hn
  by_contra h
  exact hn (Function.extend_apply' (f := S.coord) (fun z : S.Sample r × Fin S.N =>
    u z.1 z.2.val) 0 n h)

namespace Frame

lemma covers (f : S.Frame r) {n : ℕ} (hn : 0 < n)
    (hl : S.Y ≤ (n:ℝ) * S.radius r) (hu : (n:ℝ) ≤ S.Y * S.radius r) :
    ∃ z : S.Sample r × Fin S.N, S.coord z = n := by
  let k := (n-1) / S.N
  let v : Fin S.N := ⟨(n-1) % S.N, Nat.mod_lt _ f.Npos⟩
  let i := k / S.Q
  let u : Fin S.Q := ⟨k % S.Q, Nat.mod_lt _ f.Qpos⟩
  have he : (i*S.Q + u.val)*S.N + 1 + v.val = n := by
    have h₁ : i*S.Q + u.val = k := Nat.div_add_mod' _ _
    rw [h₁]
    have h₂ : k*S.N + v.val = n-1 := Nat.div_add_mod' _ _
    omega
  have hr := cell_interval (i := i) u.isLt v.isLt
  rw [he] at hr
  have h₁ : (i:ℝ) * S.span ≤ n := by exact_mod_cast hr.1.le
  have h₂ : (n:ℝ) ≤ (i:ℝ)*S.span + S.span := by exact_mod_cast hr.2
  have hi : i ∈ S.cells r := (f.mem i).mpr ⟨h₁.trans hu, hl.trans
    (mul_le_mul_of_nonneg_right h₂ (zero_le_one.trans f.rad_one))⟩
  exact ⟨((⟨i,hi⟩,u),v),he⟩

lemma covers_window (f : S.Frame r) {a : Word} (ha : InWindow S.Y (r+S.ξ) a) :
    S.Covered r a := by
  intro n hn
  obtain ⟨hl,hu⟩ := ha n hn
  have hn' : 0 < n := by
    by_contra! hz
    rw [show n = 0 by omega, Nat.cast_zero, zero_mul] at hl
    exact f.Ypos.not_ge hl
  exact f.covers hn' hl hu

lemma assemble_window (f : S.Frame r) (u : S.Sample r → Word) :
    InWindow S.Y (r+2*S.ξ) (S.assemble u) := by
  intro n hn
  obtain ⟨z,rfl⟩ := assemble_covered u n hn
  obtain ⟨hl,hu⟩ := S.cell_interval_point z.1 z.2
  exact f.enlarged z.1.1.property hl.le hu

end Frame

lemma assemble_aligned {W : Waves} {K : ℝ} {u : S.Sample r → Word}
    (hW : Relative W) (hK : 0 ≤ K) (hu : ∀ x, W.Scaled K (u x)) :
    W.Aligned S.N K (S.assemble u) := by
  refine ⟨hK, ?_, ?_⟩
  · by_contra hn
    obtain ⟨z,hz⟩ := assemble_covered u 0 hn
    have h := (S.point_bounds z.1 z.2).1
    change S.point z.1 z.2 = 0 at hz
    omega
  intro i
  rw [Nat.add_mul, one_mul]
  by_cases hi : ∃ x : S.Sample r, S.block x = i
  · obtain ⟨x,rfl⟩ := hi
    have he : cut (S.block x * S.N) (S.block x * S.N + S.N) (S.assemble u) =
        plant (S.block x * S.N) S.N (u x) := by
      funext n
      by_cases hn : S.block x * S.N < n ∧ n ≤ S.block x * S.N + S.N
      · let v : Fin S.N := ⟨n - S.block x * S.N - 1, by omega⟩
        have hv : S.point x v = n := by unfold point start; dsimp [v]; omega
        simp only [cut, plant, ite_eq_left hn]
        have he := assemble_point u x v
        rw [hv] at he
        exact he
      simp [cut, plant, hn]
    rw [he]
    exact hW.plant_scaled _ _ (hu x)
  · have he : cut (i*S.N) (i*S.N + S.N) (S.assemble u) = 0 := by
      funext n
      by_cases hn : i*S.N < n ∧ n ≤ i*S.N + S.N
      · simp only [cut, ite_eq_left hn, Pi.zero_apply]
        by_contra h
        obtain ⟨z,hz⟩ := assemble_covered u n h
        change S.block z.1 * S.N + 1 + z.2.val = n at hz
        exact hi ⟨z.1, (digits (i := S.block z.1) (j := i) (v := n - i*S.N - 1)
          z.2.isLt (by omega) (by omega)).1⟩
      simp [cut, hn]
    rw [he]
    exact Waves.Scaled.zero W K

end Chowla.Raise.Stage

