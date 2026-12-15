module

public import Chowla.Rows.Setting
public import Chowla.Combine.Upper

/-! # The common public record

For a prime query at a site v, the decoder reconstructs the row residue from
the hypothesis that the site is a hit. The record itself stores no such
prime or residue. All dictionary ties use one fixed rule.
-/

@[expose] public section
noncomputable section
open Finset Real Chowla.Entropy Chowla.Entropy.Haar Chowla.Law
open scoped BigOperators
namespace Chowla.Rows

variable {J α β : Type*} [Fintype J] {M P H m p : ℕ} [NeZero M] {b : J → Bin}
variable {W : ℕ → ℝ} {B R δ : ℝ}

abbrev Alphabet (β : Type*) (m : ℕ) (b : J → Bin) := β × Fin (m * Fixed.q b)

def trainD (b : J → Bin) (W : ℕ → ℝ) (c : Fixed.Choice b) :=
  tilt (Fixed.d b c) W (Fixed.U b c)

def trainP (b : J → Bin) (W : ℕ → ℝ) (p : ℕ) (c : Fixed.Choice b) :=
  tilt p W (Erase.mark (Fixed.d b c))

namespace Setting

variable (s : Setting M P H m b W B R δ)

theorem public_pos (s : Setting M P H m b W B R δ) : 0 < m * Fixed.q b :=
  Nat.mul_pos s.m_pos (Fixed.q_pos _)

/-- The stored upper word and the public starting residue. -/
def record (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ) :
    Alphabet β m b :=
  (z X n, ⟨n % (m * Fixed.q b), Nat.mod_lt _ s.public_pos⟩)

theorem record_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n) :
    (s.record z X n).2.val ≡ n [MOD m * Fixed.q b] := by
  simp [record, Nat.ModEq]

theorem D_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) :
    Depends (m * Fixed.q b) (trainD b W c) :=
  (((Depends.mark _).of_dvd ((d_dvd b c).trans (dvd_mul_left _ m))).mul
    (s.depends.of_dvd (dvd_mul_right _ _))).mul
    ((Fixed.U_dep b c).of_dvd (dvd_mul_left _ m))

theorem P_dep (s : Setting M P H m b W B R δ) (c : Fixed.Choice b) (p : ℕ) :
    Depends (p * (m * Fixed.q b)) (trainP b W p c) :=
  (((Depends.mark _).of_dvd (dvd_mul_right _ _)).mul
    (s.depends.of_dvd ((dvd_mul_right _ (Fixed.q b)).trans (dvd_mul_left _ p)))).mul
    ((Depends.mark _).of_dvd (((d_dvd b c).trans (dvd_mul_left _ m)).trans
      (dvd_mul_left _ p)))

theorem prime_public (s : Setting M P H m b W B R δ) (hp : p ∈ primes P) :
    p.Coprime (m * Fixed.q b) := by
  refine (s.prime_cop p hp).symm.mul_right ?_
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun q hq => ?_
  exact s.prime_suffix hp (mem_biUnion.mpr ⟨i, mem_univ _, hq⟩)

def query (s : Setting M P H m b W B R δ) (d : Alphabet β m b)
    (hp : p ∈ primes P) (v : ℕ) : ℕ :=
  (Nat.chineseRemainder (s.prime_public hp) (p - v%p) d.2.val).val

theorem query_mod (s : Setting M P H m b W B R δ) (z : ℕ → ℕ → β) (X n : ℕ)
    (hp : p ∈ primes P) (v : ℕ) (hv : p ∣ n+v) :
    s.query (s.record z X n) hp v ≡ n [MOD p * (m * Fixed.q b)] := by
  have he : p ∣ (p - v%p) + v := by
    rw [dvd_at_remainder, Nat.sub_add_cancel (Nat.mod_lt _ (mem_primes.mp hp).2.pos).le]
  have h : p - v%p ≡ n [MOD p] :=
    Nat.ModEq.add_right_cancel' v ((Nat.modEq_zero_iff_dvd.mpr he).trans
      (Nat.modEq_zero_iff_dvd.mpr hv).symm)
  have hs := (Nat.chineseRemainder (s.prime_public hp) (p - v%p)
    (s.record z X n).2.val).prop
  exact (Nat.modEq_and_modEq_iff_modEq_mul (s.prime_public hp)).mp
    ⟨hs.1.trans h, hs.2.trans (s.record_mod z X n)⟩

variable [Fintype α] [Nonempty α]

/-- The two lifted dictionaries. -/
def Dwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (c : Fixed.Choice b) :=
  liftWords (s.composite c).divisor (s.composite c).short A

def Pwords (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ) (hp : p ∈ primes P) :=
  liftWords (s.prime hp).divisor (s.prime hp).short A

/-- The fitted composite label and its block. -/
def Dletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : α :=
  best (fun a => distance (trainD b W c) d.2.val (s.Dwords A c a) (U d.1))

def Dword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (c : Fixed.Choice b) : Fin (P*H) → ℝ :=
  s.Dwords A c (s.Dletter A U d c)

def Dblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (c : Fixed.Choice b) : Block (P*H) :=
  fun X n => s.Dword A U (s.record z X n) c

variable [DecidableEq J]

def Pletter (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) : α :=
  best (fun a => objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a))

def Pword (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (hp : p ∈ primes P) (n : ℕ) :
    Fin (P*H) → ℝ :=
  s.Pwords A hp (s.Pletter A U d hp n)

def Pblock (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β) (hp : p ∈ primes P) : Block (P*H) :=
  fun X n => s.Pword A U (s.record z X n) hp n

/-- This decoder uses only the record, the queried prime and the queried site. -/
def decode (s : Setting M P H m b W B R δ) (A : α → Fin H → ℝ)
    (U : β → Fin (P*H) → ℝ) (d : Alphabet β m b) (p : ℕ) (v : Fin (P*H)) : ℝ :=
  if hp : p ∈ primes P then s.Pword A U d hp (s.query d hp v.val) v else 0

include s
variable {A : α → Fin H → ℝ} (U : β → Fin (P*H) → ℝ) (z : ℕ → ℕ → β)

theorem decodes (h : ∀ a i, |A a i| ≤ 1) :
    Combine.Decodes P H B W (s.record z) (s.decode A U) := by
  constructor
  · intro d p hp v
    rw [decode, dite_eq_left hp]
    exact lift_one h (s.prime hp).divisor (s.prime hp).short _ _
  refine ⟨fun d v => W (d.2.val + v.val), fun d v => ⟨s.nonneg _,s.bound _⟩, ?_⟩
  intro X n v
  exact s.depends _ _ (((s.record_mod z X n).of_dvd (dvd_mul_right _ _)).add_right _)

theorem decode_hit (A : α → Fin H → ℝ) (X n : ℕ)
    (hp : p ∈ primes P) (v : Fin (P*H)) (hv : p ∣ n+v.val) :
    s.decode A U (s.record z X n) p v = s.Pblock A U z hp X n v := by
  have he := s.query_mod z X n hp v.val hv
  let d := s.record z X n
  have hh (a) :
      objective (trainP b W p) (s.query d hp v.val) (s.Dword A U d) (s.Pwords A hp a) =
      objective (trainP b W p) n (s.Dword A U d) (s.Pwords A hp a) := by
    refine expect_congr rfl fun c _ => expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.P_dep c p _ _ (he.add_right i.val))
  rw [decode, dite_eq_left hp]
  unfold Pblock Pword Pletter
  rw [funext hh]

omit [DecidableEq J] in
theorem Dbest (A : α → Fin H → ℝ) (X n : ℕ) (c : Fixed.Choice b) (a : α) :
    distance (trainD b W c) n (s.Dblock A U z c X n) (U (z X n)) ≤
      distance (trainD b W c) n (s.Dwords A c a) (U (z X n)) := by
  have he (w : Fin (P*H) → ℝ) : distance (trainD b W c) n w (U (z X n)) =
      distance (trainD b W c) (s.record z X n).2.val w (U (z X n)) := by
    refine expect_congr rfl fun i _ => ?_
    exact congrArg (· * _) (s.D_dep c _ _ ((s.record_mod z X n).symm.add_right i.val))
  rw [he, he (s.Dwords A c a)]
  exact best_le (fun a => distance (trainD b W c) (s.record z X n).2.val
    (s.Dwords A c a) (U (z X n))) a

end Setting
end Chowla.Rows
