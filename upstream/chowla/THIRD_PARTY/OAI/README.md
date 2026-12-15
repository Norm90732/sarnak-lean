# OpenAI progressions sources

The files in [OAI/Combinatorics/Progressions](../../OAI/Combinatorics/Progressions) come from [openai/math, revision `0a7d702ba75db81ba09de7600adeefcd637588c1`](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/Combinatorics/Progressions). They are distributed under the [Apache License 2.0](LICENSE).

The selection follows the imports of the Chowla proof. It includes the [integer interval inverse theorem](../../OAI/Combinatorics/Progressions/Lattices/NativeIntegerIntervalInverse.lean) and the rational filtered nilmanifold estimates used in the proof. The corresponding paper is [Quasipolynomial Bounds for Arithmetic Progressions](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf).

The port uses Lean 4.35.0 and its module system. It marks public imports, exposes definitions and sets the implicit-variable convention explicitly. Further changes include splitting or moving some lemmas to reduce imports, qualifying names, and adjusting proofs for changes to Mathlib's smoothness, measure and linear algebra APIs. Each adapted source carries a modification notice.

The [GRH statement](../../Chowla/GRH/Statement.lean) and [standalone challenge](../../Challenge.lean) separately adapt the primitive-character declaration from [the Formal Conjectures material in the same release](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean). Their original copyright and license notices are retained. The proof of GRH is external to this package.
