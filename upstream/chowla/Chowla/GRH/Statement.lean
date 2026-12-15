/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

This file was modified.
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Dirichlet GRH in the primitive-character formulation -/

@[expose] public section
noncomputable section
namespace Chowla
namespace GRH

open scoped Classical

/-- Trivial zeros for a primitive character. In modulus one these are
the negative even integers. Otherwise they are the negative odd integers
for an odd character and the nonpositive even integers for an even character. -/
def trivialZeros {q : ℕ} (χ : DirichletCharacter ℂ q) : Set ℤ :=
  if q = 1 then {-2 * (n + 1) | (n : ℕ) } else
    if χ.Odd then { -2 * n - 1 | (n : ℕ) } else
      { - 2 * n | (n : ℕ) }

end GRH

/-- Every nontrivial zero of the Dirichlet L-function of a primitive
character of positive modulus has real part one half. This is the statement
of `OAI.NumberTheory.GRH.generalized_riemann_hypothesis`. -/
def DirichletGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (_ : χ.IsPrimitive) (s : ℂ) (_ : χ.LFunction s = 0)
    (_ : s ∉ Int.cast '' GRH.trivialZeros χ), s.re = 1 / 2

end Chowla
